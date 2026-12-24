/* Normalize state from a stable, processed IgH domain. This header does
 * not invoke the master, request devices, create traffic or read registers.
 * Use one independently checked slave configuration per expected station.
 * The synchronization and coherence evidence must come from the host. */
#ifndef CLOCKWING_ETHERLAB_H
#define CLOCKWING_ETHERLAB_H
#include "clockwing.h"
#include <ecrt.h>

static inline int cw_igh_sample(cw_sample *sample, const cw_info *expected,
    const ec_master_state_t *master, const ec_domain_state_t *domain,
    const ec_slave_config_state_t *required, size_t count,
    int synchronized, int coherent) {
    if (!sample) return CW_ARGUMENT;
    sample->flags = 0;
    sample->stations = 0;
    sample->working_counter = 0;
    if (!expected || expected->abi != CW_ABI || !master || !domain ||
        !required || !count || count != expected->stations) return CW_ARGUMENT;
    sample->stations = master->slaves_responding;
    sample->working_counter = domain->working_counter;
    if (master->link_up) sample->flags |= CW_LINK;
    if (domain->wc_state == EC_WC_COMPLETE) sample->flags |= CW_COMPLETE;
    int op = master->al_states == EC_AL_STATE_OP;
    for (size_t i = 0; i < count; ++i) {
        if (!required[i].online || !required[i].operational ||
            required[i].al_state != EC_AL_STATE_OP) op = 0;
    }
    if (op) sample->flags |= CW_OPERATIONAL;
    if (synchronized == 1) sample->flags |= CW_SYNCHRONIZED;
    if (coherent == 1) sample->flags |= CW_COHERENT;
    return 0;
}
#endif
