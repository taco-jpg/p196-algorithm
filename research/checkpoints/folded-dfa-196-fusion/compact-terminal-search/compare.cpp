#include "compact.hpp"

int main(int argc,char** argv) {
    assert(argc==2);
    auto seed=stoul(argv[1]);
    mt19937 random(seed);
    const int n=51+random()%29;
    DFA d;
    d.table.resize(n);
    d.masks.resize(n);
    for (int s=0;s<n;++s)
        for (auto& target : d.table[s]) {
            if (seed%2 && s>0)
                target=s<n/2 ? 1+random()%(n/2-1) : n/2+random()%(n-n/2);
            else
                target=random()%n;
        }

    size_t cap_hits=0, exhaustions=0, witnesses=0;
    for (int masks=0;masks<6;++masks) {
        for (int& mask : d.masks) {
            if (masks==0) mask=0;
            else if (masks==1) mask=2047;
            else if (masks==2) mask=(&mask-&d.masks[0]<n/2 && random()%4==0 ? 2047 : 0);
            else mask=random()%2048;
        }
        for (int limit : {1,3,30}) assert(unsafe(d,limit)==archived_unsafe(d,limit));
#ifdef P196_PRUNE_OUTPUT
        const int cap=n*n*160+256;
        auto a=archived_check(d,1,36,cap);
        auto b=check(d,1,36,cap);
        assert(a.cs.empty()==b.cs.empty());
        if (a.cs.empty()) {
            assert(a.exhausted && b.exhausted && b.visited<=a.visited);
            exhaustions++;
        } else {
            assert(b.cs.size()==1);
            const auto& w=b.cs.front();
            assert(d.accept(w.in) && stepword(w.in)==w.out && !d.accept(w.out));
            witnesses++;
        }
#else
        for (int cap : {1000,2500,10000}) {
            for (int batch : {1,30,200}) {
                auto a=archived_check(d,batch,36,cap);
                auto b=check(d,batch,36,cap);
                assert(a.visited==b.visited && a.exhausted==b.exhausted && a.cs.size()==b.cs.size());
                for (size_t i=0;i<a.cs.size();++i) {
                    const auto& x=a.cs[i];
                    const auto& y=b.cs[i];
                    assert(x.in==y.in && x.out==y.out && x.fails==y.fails);
                }
                cap_hits+=!b.exhausted && b.visited>=size_t(cap);
                exhaustions+=b.exhausted;
                witnesses+=b.cs.size();
            }
        }
#endif
    }
#ifdef P196_PRUNE_OUTPUT
    assert(exhaustions>0 && witnesses>0);
#else
    assert(cap_hits>0 && exhaustions>0 && witnesses>0);
#endif
    cout<<argv[1]<<' '<<n<<' '<<cap_hits<<' '<<exhaustions<<' '<<witnesses<<'\n';
}
