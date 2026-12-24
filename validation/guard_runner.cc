// Differential driver for the synchronous circuit produced by Yosys.
// One file record represents a rising edge. No clock rate is measured.
#include <cstdint>
#include <fstream>
#include <iostream>
#include "guard.cc"

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    if (!input) return 2;
    cxxrtl_design::p_cw__guard dut;
    using word = std::uint32_t;
    static_assert(sizeof(dut.p_offer__data.data) == 128);
    word n = 0;
    unsigned char raw[113*4];
    while (input.read(reinterpret_cast<char *>(raw), sizeof(raw))) {
        word v[113];
        for (int i=0; i<113; ++i) {
            v[i] = word(raw[4*i]) | (word(raw[4*i+1])<<8) |
                   (word(raw[4*i+2])<<16) | (word(raw[4*i+3])<<24);
        }
        dut.p_clk.set<word>(0);
        dut.p_reset.set<word>(v[0]);
        dut.p_health.set<word>(v[1]);
        dut.p_arm.set<word>(v[2]);
        dut.p_arm__session.set<word>(v[3]);
        dut.p_sample__valid.set<word>(v[4]);
        dut.p_sample__age.set<word>(v[5]);
        dut.p_offer__valid.set<word>(v[6]);
        dut.p_offer__session.set<word>(v[7]);
        dut.p_offer__job.set<word>(v[8]);
        dut.p_offer__status.set<word>(v[9]);
        for (unsigned i=0;i<32;++i) dut.p_offer__data.data[i] = v[10+i];
        dut.step();
        dut.p_clk.set<word>(1);
        dut.step();
        word w[71] = {dut.p_tick.get<word>(), dut.p_session.get<word>(),
                      dut.p_job.get<word>(), dut.p_cause.get<word>(),
                      dut.p_released.get<word>(), dut.p_published.get<word>(),
                      dut.p_saved.get<word>()};
        for (unsigned i=0;i<32;++i) {
            w[7+i]=dut.p_visible.curr.data[i];
            w[39+i]=dut.p_staged.curr.data[i];
        }
        for (int i=0;i<71;++i) if(w[i]!=v[42+i]) {
            std::cerr << "Edge " << n << " word " << i << " got "
                      << w[i] << " expected " << v[42+i] << "\n";
            return 1;
        }
        ++n;
    }
    if (!n || !input.eof() || input.gcount()) return 2;
    std::cout << n << "\n";
}
