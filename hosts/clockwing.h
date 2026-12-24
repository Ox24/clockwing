/* Clockwing offline host ABI. One handle per controller. The owner must
 * supply valid, distinct, stable buffers and serialize ALL calls per handle.
 * See docs/domain.md for the time, receipt and supervision contracts. */
#ifndef CLOCKWING_HOST_H
#define CLOCKWING_HOST_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#define CW_ABI 1u
typedef struct cw_handle cw_handle;
typedef uint64_t (*cw_clock_ns)(void *context);

typedef struct {
    uint32_t abi, domain_bytes, sources, stations, expected_counter;
    uint32_t period_us, phase_us, jitter_us, prepare_us, tail_us;
    uint32_t latch_us, uncertainty_us, vm_bytes, controller_bytes;
    /* Absolute bit number, or UINT32_MAX when no diagnostic bit is mapped. */
    uint32_t marker;
} cw_info;

enum cw_flags {
    CW_LINK = 1u, CW_COMPLETE = 2u, CW_OPERATIONAL = 4u,
    CW_SYNCHRONIZED = 8u, CW_COHERENT = 16u
};

typedef struct {
    uint64_t job, read_ns;
    uint32_t session, stations, working_counter, flags;
} cw_sample;

typedef struct {
    uint64_t job, nominal_ns;
    uint32_t session, healthy;
} cw_source;

typedef struct {
    uint64_t job, gate_ns, until_ns;
    uint32_t session, fault, reject, index, input_age_us, age_valid;
} cw_offer;

enum cw_result {
    CW_OFFERED = 0, CW_ARGUMENT = -1, CW_LOCKED = -2, CW_MISSING_RECEIPT = -3,
    CW_UNEXPECTED_RECEIPT = -4, CW_WRONG_RECEIPT = -5, CW_LATE_RECEIPT = -6,
    CW_TIME = -7, CW_WAKE = -8, CW_WORK = -9, CW_IMAGE = -10,
    CW_INCOHERENT = -11, CW_EXHAUSTED = -12, CW_RESTART = -13
};

enum cw_fault {
    CW_ACCEPT = 0, CW_INVALID = 1, CW_SEQUENCE = 2, CW_INPUT = 3,
    CW_ARITHMETIC = 4, CW_ASSERTION = 5, CW_CLOCK = 6, CW_LATE = 7,
    CW_STALE = 8, CW_PRECONDITION = 9, CW_POSTCONDITION = 10
};

enum cw_reject {
    CW_NONE = 0, CW_NO_LINK = 1, CW_STATIONS = 2, CW_STATE = 3,
    CW_INCOMPLETE = 4, CW_COUNTER = 5, CW_NO_SYNC = 6, CW_GENERATION = 7,
    CW_SOURCE_COUNT = 8, CW_SOURCE_HEALTH = 9, CW_SOURCE_GENERATION = 10,
    CW_SOURCE_TIME = 11, CW_RESOLUTION = 12, CW_RESPONSE = 13
};

/* Setup and teardown only. create allocates one opaque controller. */
int32_t cw_describe(uint32_t abi, cw_info *info);
cw_handle *cw_create(uint32_t abi, uint32_t session, uint64_t first_job);
void cw_destroy(cw_handle *handle);

/* The incoming sample describes the observed generation. The expected
 * generation belongs to the controller. Each source refers to one link in
 * profile order. Both buffers have exactly width bytes. On a negative return
 * the handle is stopped and neither output may be used. On zero, inspect
 * offer->fault. A valid fallback offer also needs a handoff receipt.
 * clock_fn runs once after preparation and must not re-enter this handle.
 * The callback, buffers and device clock are the caller's responsibility. */
int32_t cw_scan(cw_handle *handle, const cw_sample *sample,
                const cw_source *sources, size_t count,
                const uint8_t *input, size_t width, uint8_t *shadow,
                cw_clock_ns clock_fn, void *clock_context, cw_offer *offer);

/* Return 0 on success. A receipt records the actual local transfer.
 * A late receipt cannot undo a write. Stop on any transfer failure. */
int32_t cw_handed(cw_handle *handle, uint32_t session, uint64_t job,
                  uint64_t completed_ns);
int32_t cw_stop(cw_handle *handle);
int32_t cw_rearm(cw_handle *handle, uint32_t new_session, uint64_t later_job);

#ifdef __cplusplus
}
#endif
#endif
