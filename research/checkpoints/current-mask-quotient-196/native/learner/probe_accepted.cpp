#include "core.hpp"
#include "terminals.hpp"

// Bounded incomplete discovery. Every sampled word is accepted by the exact
// saved original matrix; no successful search is interpreted as closure.
int main(int argc,char** argv) {
    if(argc!=8)return 2;
    ifstream input(argv[1]);DFA d;if(!read_table(input,d))return 3;
    uint64_t seed=stoull(argv[2]);int tries=stoi(argv[3]),low=stoi(argv[4]),high=stoi(argv[5]),look=stoi(argv[6]);
    string prefix=argv[7];
    if(low<1||high<low||high>200||tries<1||look<0)return 3;
    mt19937_64 rng(seed);
    vector<vector<uint8_t>> reach(high+1,vector<uint8_t>(d.table.size()));
    for(size_t q=0;q<d.table.size();++q)reach[0][q]=d.masks[q]!=0;
    for(int length=1;length<=high;++length)
        for(size_t q=0;q<d.table.size();++q)
            for(int x=0;x<19;++x)if(reach[length-1][d.table[q][x]]){reach[length][q]=1;break;}
    auto actual=orbit(126);map<pair<int,int>,int> seed_cell;
    for(int t=126;t>=0;--t)seed_cell[{d.run(actual[t]),actual[t].back()-'A'}]=t;
    ofstream samples(prefix+".samples.tsv"),counterexamples(prefix+".counterexamples.tsv");
    vector<int> admissible_lengths;
    for(int length=low;length<=high;++length)
        for(int x=1;x<19;++x)if(reach[length-1][d.table[0][x]]){admissible_lengths.push_back(length);break;}
    if(admissible_lengths.empty()){cout<<"NO_ACCEPTED_WORD_IN_BOUNDED_LENGTHS\n";return 0;}
    int closure_failures=0,nonliteral=0;
    set<W> unique;
    for(int trial=0;trial<tries;++trial) {
        const int length=admissible_lengths[trial%admissible_lengths.size()];
        int q=0;W word;
        for(int offset=0;offset<length;++offset) {
            vector<int> choices;
            for(int x=offset?0:1;x<19;++x)if(reach[length-offset-1][d.table[q][x]])choices.push_back(x);
            assert(!choices.empty());
            int x=trial?choices[rng()%choices.size()]:choices.front();
            word+=char('a'+x);q=d.table[q][x];
        }
        vector<int> centers;
        for(int center=0;center<11;++center)if(d.masks[q]>>center&1)centers.push_back(center);
        assert(!centers.empty());int center=trial?centers[rng()%centers.size()]:centers.front();word+=char('A'+center);
        assert(valid(word)&&d.accept(word));
        W successor=stepword(word);bool closed=d.accept(successor);int distance=eventually(word,look);
        auto cell=seed_cell.find({q,center});int origin=cell==seed_cell.end()?-1:cell->second;
        nonliteral+=find(actual.begin(),actual.end(),word)==actual.end();
        samples<<trial<<'\t'<<word<<'\t'<<successor<<'\t'<<closed<<'\t'<<distance<<'\t'<<origin<<'\t'<<q<<'\t'<<center<<'\n';
        if(!closed&&unique.insert(word).second){++closure_failures;counterexamples<<word<<'\t'<<successor<<'\t'<<distance<<'\t'<<origin<<'\t'<<q<<'\t'<<center<<'\n';}
        if(distance>=0&&origin>=0) {
            cout<<"REFUTED "<<origin<<' '<<distance<<' '<<word<<'\n';
            cerr<<"PROBE tries="<<trial+1<<" accepted_nonliteral="<<nonliteral<<" closure_failures="<<closure_failures<<" seed="<<seed<<" min_length="<<admissible_lengths.front()<<" max_length="<<high<<'\n';
            return 0;
        }
    }
    cout<<"INCOMPLETE_DISCOVERY\n";
    cerr<<"PROBE tries="<<tries<<" accepted_nonliteral="<<nonliteral<<" closure_failures="<<closure_failures<<" seed="<<seed<<" min_length="<<admissible_lengths.front()<<" max_length="<<high<<'\n';
    return !samples||!counterexamples;
}
