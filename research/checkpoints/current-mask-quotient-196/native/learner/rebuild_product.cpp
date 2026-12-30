#include "core.hpp"
#include "automata.hpp"
#include "terminals.hpp"
// Deterministic table construction only: no learning, closure, or search.
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    ifstream learner_in(argv[1]),guard_in(argv[2]);DFA learner,guard;
    if(!read_table(learner_in,learner)||!read_table(guard_in,guard))return 3;
    const int depth=stoi(argv[3]);
    DFA product;
    if(depth==0)product=meet(learner,guard,2000000);
    else product=meet(meet(learner,depth==1?safe_base():safe_prefix(depth),2000000),guard,2000000);
    product.dump(cout);return !cout;
}
