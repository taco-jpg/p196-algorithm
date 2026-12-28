#include "automata.hpp"
#include "terminals.hpp"

DFA affine(int modulus, int family, int offset) {
    DFA d;
    d.table.resize(modulus);
    d.masks.resize(modulus);
    for (int s=0; s<modulus; ++s) {
        for (int x=0; x<19; ++x) {
            int a=0, b=0;
            switch (family) {
            case 0: a=2*(1+(x+offset)%7); b=x+offset; break;
            case 1: a=2*(1+(x/3+offset)%7); b=x*x+offset; break;
            case 2: a=3*(1+(x+offset)%5); b=x+offset*(x%3); break;
            case 3: a=x<9?2:x==9?6:10; b=(x+1)*(x+offset); break;
            case 4: a=x<10?4:8; b=x*x+offset*x+offset; break;
            case 5: a=x<9?3:x==9?9:6; b=x*x+offset; break;
            }
            d.table[s][x]=(a*s+b)%modulus;
        }
    }
    return d;
}

int main() {
    auto actual=orbit(650);
    auto negatives=quickneg(3,96);
    vector<DFA> filters(1);
    for (int depth=1; depth<=3; ++depth) filters.push_back(safe_prefix(depth));
    for (int modulus:{44,48,54,60,64,72,84,96,108,120,144,192,216,256,360,512,720}) {
        for (int family=0; family<6; ++family) for (int shift:{0,1,5,11}) {
            auto d=affine(modulus,family,shift);
            for (int k=0;k<=3;++k) {
                DFA table=k?meet(d,filters[k]):d;
                cout<<modulus<<' '<<family<<' '<<shift<<' '<<k<<' '<<table.table.size()<<' ';
                auto result=solve_terminals(table,actual,negatives,actual.size(),400000);
                if(result.t>=0)prove(table,result,actual);
                if(result.t==-1) {
                    assert(table.accept("hK") && unsafe(table,1).empty());
                    string tag=to_string(modulus)+"-"+to_string(family)+"-"+to_string(shift)+"-"+to_string(k);
                    ofstream output("candidate-"+tag+".dfa");
                    table.dump(output);
                }
                result.dump(cout);
            }
        }
    }
}
