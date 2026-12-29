#include "current_mask.hpp"
#include "terminals.hpp"

int main(int argc,char** argv) {
    if(argc!=8) return 2;
    ifstream learner_in(argv[1]), guard_in(argv[2]), negatives_in(argv[3]);
    DFA learner, guard;
    if(!read_table(learner_in,learner) || !read_table(guard_in,guard) || !negatives_in) return 3;
    int seed_count=stoi(argv[4]), cap=stoi(argv[5]);
    if(seed_count<1 || seed_count>1000 || cap<1000) return 3;
    // Preserve the full product, including the separate eleven-center mask.
    DFA immediate=safe_prefix(stoi(argv[7]));
    DFA monitored=meet(learner,immediate,2000000);
    DFA product=meet(monitored,guard,2000000);
    {
        ofstream f(string(argv[6])+".initial.dfa");
        product.dump(f);
        if(!f) return 3;
    }
    cerr<<"NEW_PRODUCT learner="<<learner.table.size()<<" guard="<<guard.table.size()
        <<" safety="<<immediate.table.size()<<" monitored="<<monitored.table.size()
        <<" product="<<product.table.size()<<" seed_count="<<seed_count<<" cap="<<cap<<'\n';
    vector<pair<W,int>> negatives=quickneg(2,38);
    for(W word;negatives_in>>word;) {
        if(!valid(word)) throw runtime_error("invalid negative word");
        int distance=eventually(word,100);
        if(distance<0) throw runtime_error("negative without terminating trace");
        negatives.emplace_back(word,distance);
    }
    auto actual=orbit(seed_count-1);
    auto proof=solve_terminals(product,actual,negatives,seed_count,cap);
    {
        ofstream f(string(argv[6])+".saturated.dfa");
        product.dump(f);
        if(!f) return 3;
    }
    if(proof.t>=0) {
        prove(product,proof,actual);
        cout<<"REFUTED ";proof.dump(cout);
    } else if(proof.t==-2) cout<<"INCOMPLETE\n";
    else {
        cout<<"EXACT_COMPLETION\n";
        product.dump(cout);
    }
}
