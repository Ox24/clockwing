/* Every signed 16-bit request through a mixed-width, unaligned domain. */
#include "clockwing.h"
#ifdef NDEBUG
#error This test harness requires assertions to be enabled
#endif
#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint64_t gate(void *p) {return *(const uint64_t *)p;}

int main(void) {
    cw_info info;
    assert(cw_describe(CW_ABI, &info) == 0 && info.sources == 0 &&
           info.domain_bytes == 14 && info.period_us == 250);
    cw_handle *vm = cw_create(CW_ABI, 3, 0);
    assert(vm != NULL);
    unsigned clamped = 0;
    for (uint32_t j = 0; j < 65536; ++j) {
        cw_sample sample = {0};
        sample.job = j;
        sample.read_ns = j * UINT64_C(250000) + 9999;
        sample.session = 3;
        sample.stations = 2;
        sample.working_counter = 4;
        sample.flags = CW_LINK | CW_COMPLETE | CW_OPERATIONAL |
                       CW_SYNCHRONIZED | CW_COHERENT;
        uint64_t time = sample.read_ns + 46000;
        /* Low = -200, high = 100. No native unaligned loads. */
        uint8_t input[14] = {0x3c, (uint8_t)j, (uint8_t)(j >> 8), 0x38, 0xff,
           0xff, 0xff, 100, 0, 0x44, 0xcc, 0x3f, 0x9a, 0x22};
        uint8_t shadow[14] = {0};
        cw_offer out;
        int rc = cw_scan(vm, &sample, NULL, 0, input, 14, shadow, gate, &time, &out);
        assert(rc == CW_OFFERED && out.fault == CW_ACCEPT && out.job == j);
        assert(cw_handed(vm, 3, j, time+10000)==0);
        int32_t req = j < 32768 ? (int32_t)j : (int32_t)j - 65536;
        int32_t expect = req < -200 ? -200 : (req > 100 ? 100 : req);
        clamped += expect != req;
        input[11] = (uint8_t)(uint16_t)expect;
        input[12] = (uint8_t)((uint16_t)expect >> 8);
        assert(memcmp(input, shadow, 14) == 0);
    }
    printf("65536,%u\n", clamped);
    cw_destroy(vm);
    return 0;
}
