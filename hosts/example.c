/* In-process dry run for devices/diverter.domain, with a synthetic clock.
 * Compile with CW_IGH to also test the EtherLab state translation. */
#ifdef __MINGW32__
#define __USE_MINGW_ANSI_STDIO 1
#endif
#include "clockwing.h"
#ifdef NDEBUG
#error This test harness requires assertions to be enabled
#endif
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#ifdef CW_IGH
#include "etherlab.h"
#endif

struct simulated_clock { uint64_t gate; unsigned calls; };

static uint64_t read_clock(void *context) {
    struct simulated_clock *clock = context;
    clock->calls++;
    return clock->gate;
}

static void fill(cw_sample *sample, const cw_info *info, unsigned step) {
#ifdef CW_IGH
    ec_master_state_t master = {0};
    ec_domain_state_t domain = {0};
    ec_slave_config_state_t stations[3] = {0};
    master.slaves_responding = 3;
    master.al_states = EC_AL_STATE_OP;
    master.link_up = 1;
    domain.working_counter = step == 3 ? 5 : 6;
    domain.wc_state = step == 6 ? EC_WC_INCOMPLETE : EC_WC_COMPLETE;
    for (size_t i = 0; i < 3; ++i) {
        stations[i].online = 1;
        stations[i].operational = !(i == 1 && step == 7);
        stations[i].al_state = EC_AL_STATE_OP;
    }
    int status = cw_igh_sample(sample, info, &master, &domain, stations, 3,
                               step != 8, 1);
    assert(status == 0);
#else
    (void) info;
    sample->stations = 3;
    sample->working_counter = step == 3 ? 5 : 6;
    sample->flags = CW_COHERENT | CW_LINK;
    if (step != 6) sample->flags |= CW_COMPLETE;
    if (step != 7) sample->flags |= CW_OPERATIONAL;
    if (step != 8) sample->flags |= CW_SYNCHRONIZED;
#endif
}

int main(void) {
    cw_info info;
    assert(cw_describe(CW_ABI, &info) == 0);
    assert(info.domain_bytes == 8 && info.sources == 2 && info.stations == 3);
    assert(info.expected_counter == 6 && info.phase_us == 180 && info.period_us == 1000);
    assert(info.marker == 48);
    assert(info.prepare_us == 44 && info.tail_us == 10 && info.vm_bytes == 1280);
    assert(cw_create(CW_ABI + 1, 7, 1) == NULL);
    cw_handle *vm = cw_create(CW_ABI, 7, 1);
    assert(vm != NULL);
    const uint32_t expected[] = {CW_NONE, CW_NONE, CW_COUNTER, CW_NONE,
        CW_SOURCE_GENERATION, CW_INCOMPLETE, CW_STATE, CW_NO_SYNC, CW_NONE, CW_NONE};
    const uint8_t input[8] = {8, 0, 1, 0, 0, 0x81, 0, 0};
    struct simulated_clock clock = {0};
    cw_source tags[2];
    cw_sample sample = {0};
    cw_offer result = {0};
    uint8_t shadow[8] = {0};
    printf("instance_bytes=%" PRIu32 ",vm_bytes=%" PRIu32 "\n",
           info.controller_bytes, info.vm_bytes);
    puts("job,fault,reason,command_hex,cutoff_ns");

    for (unsigned j = 1; j <= 10; ++j) {
        uint64_t base = j * UINT64_C(1000000);
        sample.job = j;
        sample.session = 7;
        sample.read_ns = base + 200000;
        fill(&sample, &info, j);
        tags[0] = (cw_source){j, base, 7, 1};
        tags[1] = (cw_source){j == 5 ? j - 1 : j, base - 40000, 7, 1};
        clock.gate = base + 244000;
        int rc = cw_scan(vm, &sample, tags, 2, input, sizeof input, shadow,
                         read_clock, &clock, &result);
        assert(rc == CW_OFFERED && clock.calls == j);
        assert(result.session == 7 && result.job == j);
        assert(result.reject == expected[j-1]);
        assert(result.fault == (expected[j-1] == CW_NONE ? CW_ACCEPT : CW_INVALID));
        assert(result.age_valid == (result.fault == CW_ACCEPT));
        assert(!result.age_valid || result.input_age_us == 255);
        assert(result.gate_ns == clock.gate && result.until_ns == base + 254000);
        assert(shadow[5] == ((j == 2 || j == 10) ? 0x85 : 0x89));
        assert(memcmp(shadow, input, 5) == 0 && shadow[6] == (j & 1u) && shadow[7] == input[7]);
        /* A local receipt is NOT a field-device acknowledgement. On the
         * last job inject a 1 ns overrun and verify that it locks the host. */
        rc = cw_handed(vm, result.session, result.job, result.until_ns + (j == 10));
        assert(rc == (j == 10 ? CW_LATE_RECEIPT : 0));
        printf("%u,%" PRIu32 ",%" PRIu32 ",%02x,%" PRIu64 "\n",
               j, result.fault, result.reject, (unsigned)shadow[5], result.until_ns);
    }
    assert(cw_scan(vm, &sample, tags, 2, input, 8, shadow,
                   read_clock, &clock, &result) == CW_LOCKED);
    assert(clock.calls == 10);
    assert(cw_rearm(vm, 7, 11) == CW_RESTART);
    assert(cw_rearm(vm, 8, 11) == 0);
    assert(cw_stop(vm) == 0);
    cw_destroy(vm);
    return 0;
}
