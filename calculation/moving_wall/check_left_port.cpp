#include <bits/stdc++.h>
#ifndef CONTROL_SOURCE
#define CONTROL_SOURCE "mw_sat5.cpp"
#endif
#define main moving_wall_solver_main
#include CONTROL_SOURCE
#undef main

// Regression fixture: the first ordinary transition in
// P196.MovingWallLeftPort.OrdinaryControl, with the high reference port taken
// from the second completion. No SCC enumeration or external solver is run.
int main() {
    const std::vector<int> p0{17,9,7,13,0,0,13,7,9,17};
    const std::vector<int> p1{17,9,7,13,17,17,13,7,9,17};
    const std::vector<int> q0{8,7,17,11,4,0,4,11,17,7,8};
    auto carry = [](const std::vector<int>& p) {
        std::vector<int> a(p.size()+1,0);
        for (size_t c=0;c<p.size();++c) a[c+1]=(p[c]+a[c])/10;
        return a;
    };
    auto a0=carry(p0), a1=carry(p1);
    auto lp=[&](int t,int c) { return c<0 ? 0 : (t==0 ? p0[c] : q0[c]); };
    auto la=[&](int,int c) { return a0[c]; };
    auto lb=[&](int,int c) { return a1[p1.size()-c]; };
    auto unused=[](int,int) { return 0; };
    std::vector<int> clock{1}, left{4,4}, right{10,10};
    std::vector<int> final_src(10,-1), final_const(q0.begin(),q0.begin()+10);
    std::vector<uint32_t> initial;
    for (int x:p0) initial.push_back(1u<<x);
    CNF formula;
    auto result=encode_strip_dp(formula,10,clock,10,left,right,lp,la,lb,
        unused,unused,unused,unused,false,true,false,false,final_src,final_const,initial);
    // This completely fixed transition leaves only two Boolean auxiliaries.
    // Check all four assignments, rather than depending on an external solver.
    int models=0;
    if (!result.unsat_dp && !formula.unsat_const && formula.nv<=2) {
        for (unsigned mask=0;mask<(1u<<formula.nv);++mask) {
            bool valid=true;
            for (const auto& clause:formula.cls) {
                bool holds=false;
                for (int lit:clause) {
                    const bool value=(mask>>(std::abs(lit)-1))&1u;
                    holds |= lit>0 ? value : !value;
                }
                valid &= holds;
            }
            models += valid;
        }
    }
    std::cout << "left-port ordinary control: unsat_dp=" << result.unsat_dp
              << " vars=" << formula.nv << " clauses=" << formula.cls.size()
              << " models=" << models << '\n';
    return models>0 ? 0 : 1;
}
