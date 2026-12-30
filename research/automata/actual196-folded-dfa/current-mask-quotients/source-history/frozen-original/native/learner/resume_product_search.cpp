#include "current_mask.hpp"

// Instrument only our driver. The original arithmetic, quotient checker,
// saturation, and original-table counterexample replay remain unchanged.
static string output_prefix;
static unsigned exported_calls=0;
Result saved_check(const DFA& original,int batch,int look,int cap) {
    const string stem=output_prefix+".call"+to_string(++exported_calls);
    const auto certified=current_mask::build(original);
    {
        ofstream f(stem+".current.dfa");original.dump(f);if(!f)throw runtime_error("mask export");
    }
    {
        ofstream f(stem+".quotient.dfa");certified.quotient.dump(f);if(!f)throw runtime_error("quotient export");
    }
    {
        ofstream f(stem+".projection.txt");
        f<<certified.projection.size()<<' '<<certified.quotient.table.size()<<'\n';
        for(int q:certified.projection)f<<q<<'\n';
        if(!f)throw runtime_error("projection export");
    }
    auto answer=check(original,batch,look,cap);
    {
        ofstream f(stem+".counterexamples.tsv");
        for(const auto& counter:answer.cs)f<<counter.in<<'\t'<<counter.out<<'\t'<<counter.fails<<'\n';
        if(!f)throw runtime_error("counterexample export");
    }
    return answer;
}

#define check saved_check
#include "terminals.hpp"
#undef check

int main(int argc,char** argv) {
    if(argc!=6)return 2;
    ifstream product_in(argv[1]),negative_in(argv[2]);
    DFA product;
    if(!read_table(product_in,product)||!negative_in)return 3;
    const int seeds=stoi(argv[3]),cap=stoi(argv[4]);
    if(seeds<1||seeds>1000||cap<1000||cap>20000000)return 3;
    output_prefix=argv[5];
    vector<pair<W,int>> negatives=quickneg(2,38);
    for(W word;negative_in>>word;) {
        if(!valid(word))throw runtime_error("invalid negative");
        int distance=eventually(word,100);
        if(distance<0)throw runtime_error("negative without decimal termination");
        negatives.emplace_back(word,distance);
    }
    auto actual=orbit(seeds-1);
    cerr<<"RESUME_PRODUCT states="<<product.table.size()<<" seeds="<<seeds<<" cap="<<cap<<'\n';
    auto proof=solve_terminals(product,actual,negatives,seeds,cap);
    {
        ofstream f(output_prefix+".saturated.dfa");product.dump(f);if(!f)return 3;
    }
    if(proof.t>=0){prove(product,proof,actual);cout<<"REFUTED ";proof.dump(cout);}
    else if(proof.t==-2)cout<<"INCOMPLETE\n";
    else {cout<<"EXACT_COMPLETION\n";product.dump(cout);}
}
