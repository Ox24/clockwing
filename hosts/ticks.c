/* Nanosecond reference decisions for devices/settle.domain. Exercise
 * a complete 1 µs by 1 µs square around the 2 ms threshold. */
#include "clockwing.h"
#ifdef NDEBUG
#error This test harness requires assertions to be enabled
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t gate(void *p) {return *(const uint64_t *)p;}

static cw_offer observe(cw_handle *vm, uint64_t *job, unsigned offset_ns,
                         int high, unsigned expected_bits) {
    cw_sample sample = {0};
    sample.flags = CW_LINK | CW_COMPLETE | CW_OPERATIONAL |
                   CW_SYNCHRONIZED | CW_COHERENT;
    sample.stations = 1;
    sample.working_counter = 3;
    sample.session = 4;
    sample.job = *job;
    sample.read_ns = sample.job * UINT64_C(1000000) + offset_ns;
    uint64_t clock = sample.read_ns + 96000;
    uint8_t bytes[2] = {(uint8_t)(high ? 0xc1 : 0x81), 0xaa};
    uint8_t shadow[2] = {0};
    cw_offer result = {0};
    int rc = cw_scan(vm, &sample, NULL, 0, bytes, 2, shadow, gate, &clock, &result);
    assert(rc == CW_OFFERED && result.job == *job);
    assert(shadow[0] == (bytes[0] | expected_bits) && shadow[1] == bytes[1]);
    rc = cw_handed(vm, result.session, result.job, sample.read_ns + 106000);
    assert(rc == 0);
    ++(*job);
    return result;
}

int main(void) {
    cw_info info;
    assert(cw_describe(CW_ABI, &info) == 0 && info.sources == 0 &&
           info.domain_bytes == 2 && info.period_us == 1000);
    cw_handle *vm = cw_create(CW_ABI, 4, 0);
    assert(vm != NULL);
    uint64_t job = 0;
    unsigned early = 0, over = 0, previous = 0;
    for (unsigned first = 1; first <= 1000; ++first) {
        for (unsigned third = 1; third <= 1000; ++third) {
            /* Force a real sampled low between runs, including the falling edge. */
            assert(observe(vm, &job, 0, 0, previous).fault == 0);
            assert(observe(vm, &job, first, 1, 0).fault == 0);
            assert(observe(vm, &job, 0, 1, 0).fault == 0);
            unsigned qualifies = third >= first;
            cw_offer r = observe(vm, &job, third, 1, qualifies ? 6 : 0);
            assert(r.reject == (qualifies ? CW_NONE : CW_RESOLUTION));
            assert(r.fault == (qualifies ? CW_ACCEPT : CW_CLOCK));
            assert(r.index == 0);
            previous = qualifies ? 8 : 0;
            early += !qualifies;
        }
    }
    for (unsigned first = 1; first <= 1000; ++first) {
        assert(observe(vm, &job, 0, 0, previous).fault == 0);
        assert(observe(vm, &job, first, 1, 0).fault == 0);
        assert(observe(vm, &job, 0, 1, 0).fault == 0);
        assert(observe(vm, &job, 0, 1, 0).fault == 0);
        unsigned fits = 3010000 + 106000 <= first + 3115000;
        cw_offer r = observe(vm, &job, 10000, 1, fits ? 6 : 0);
        assert(r.reject == (fits ? CW_NONE : CW_RESPONSE));
        assert(r.fault == (fits ? CW_ACCEPT : CW_LATE));
        previous = fits ? 8 : 0;
        over += !fits;
    }
    assert(job == 4005000);
    printf("%u,%u,%u\n", (unsigned)job, early, over);
    cw_destroy(vm);
    return 0;
}
