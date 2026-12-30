#pragma once

// Leave the archived arithmetic, transducer, and terminal driver unchanged.
#define check archived_check
#define unsafe archived_unsafe
#include "core.hpp"
#undef unsafe
#undef check

namespace compact {

struct ReverseIndex {
    vector<uint32_t> offset;
    vector<uint32_t> predecessor;

    template<class Visit>
    static void distinct_targets(Row row,Visit visit) {
        sort(row.begin(),row.end());
        for (auto it=row.begin(), last=unique(row.begin(),row.end()); it!=last; ++it)
            visit(*it);
    }

    explicit ReverseIndex(const DFA& d) : offset(d.table.size()+1) {
        for (const auto& row : d.table)
            distinct_targets(row,[&](int q){++offset[q+1];});
        partial_sum(offset.begin(), offset.end(), offset.begin());
        predecessor.resize(offset.back());
        auto next=offset;
        for (uint32_t p=0; p<d.table.size(); ++p)
            distinct_targets(d.table[p],[&](int q){predecessor[next[q]++]=p;});
    }

    vector<uint8_t> coreachable(const DFA& d) const {
        vector<uint8_t> marked(d.table.size());
        vector<uint32_t> states;
        for (uint32_t s=0; s<d.table.size(); ++s) {
            if (!d.masks[s]) continue;
            marked[s]=1;
            states.push_back(s);
        }
        for (size_t i=0; i<states.size(); ++i) {
            auto q=states[i];
            for (auto k=offset[q]; k<offset[q+1]; ++k) {
                auto p=predecessor[k];
                if (marked[p]) continue;
                marked[p]=1;
                states.push_back(p);
            }
        }
        return marked;
    }
};

class Seen {
    vector<uint32_t> slots=vector<uint32_t>(1024);

    static uint64_t mix(uint64_t key) {
        key=(key^(key>>30))*0xbf58476d1ce4e5b9ULL;
        key=(key^(key>>27))*0x94d049bb133111ebULL;
        return key^(key>>31);
    }

    size_t locate(uint64_t key,const vector<uint64_t>& keys) const {
        auto mask=slots.size()-1;
        auto i=mix(key)&mask;
        while (slots[i] && keys[slots[i]-1]!=key) i=(i+1)&mask;
        return i;
    }

public:
    bool insert(uint64_t key,const vector<uint64_t>& keys) {
        auto i=locate(key,keys);
        if (slots[i]) return false;
        if (4*(keys.size()+1)>3*slots.size()) {
            slots.assign(2*slots.size(),0);
            for (size_t j=0;j<keys.size();++j) slots[locate(keys[j],keys)]=j+1;
            i=locate(key,keys);
        }
        slots[i]=keys.size()+1;
        return true;
    }
};

struct Paths {
    vector<uint64_t> keys;
    vector<uint32_t> parent;

    explicit Paths(size_t bound) {
        keys.reserve(bound);
        parent.reserve(bound);
    }

    void append(uint64_t key,uint32_t parent_letter) {
        keys.push_back(key);
        parent.push_back(parent_letter);
    }

    W word(size_t node,int center) const {
        W result;
        for (uint32_t p=parent[node]; p; p=parent[(p>>5)-1])
            result+=char('a'+(p&31));
        reverse(result.begin(),result.end());
        result+=char('A'+center);
        return result;
    }
};

}  // namespace compact

// Each call may receive a different current-mask quotient. Rebuild its
// predecessor index on every call; no cross-call structural cache is sound.
Result compact_check(const DFA& d,int batch,int look,int cap=2000000) {
    assert(1000<=cap && cap<(1<<26));
    using namespace compact;
    const ReverseIndex reverse_index(d);
    const auto core=reverse_index.coreachable(d);
    const int dead=d.table.size();
#ifdef P196_PRUNE_OUTPUT
    const uint64_t output_count=uint64_t(dead)+1;
    auto canonical=[&](int q){return q!=dead && core[q] ? q : dead;};
#else
    const uint64_t output_count=dead;
    auto canonical=[](int q){return q;};
#endif

    Paths queue(size_t(cap)+38);
    Seen seen;
    unordered_set<W> unique;
    auto push=[&](int i,int j,int s,uint32_t parent_letter) {
        if (!core[i]) return;
        uint64_t key=(uint64_t(i)*output_count+canonical(j))*160+s;
        if (seen.insert(key,queue.keys)) queue.append(key,parent_letter);
    };
    push(0,0,80,0);
    push(0,0,131,0);
    Result ans;
    for (uint32_t a=0; a<queue.keys.size(); ++a) {
        auto key=queue.keys[a];
        int s=key%160;
        int i=(key/160)/output_count, j=(key/160)%output_count;
        auto& t=trans[s];
        for (auto [z,x,y] : t.ends) {
            if (!(d.masks[i]>>z&1)) continue;
            int target=(x<0 || j==dead ? j : d.table[j][x]);
            if (target!=dead && (d.masks[target]>>y&1)) continue;
            W w=queue.word(a,z);
            if (!unique.insert(w).second) continue;
            W v=stepword(w);
            assert(valid(w) && d.accept(w) && !d.accept(v));
            assert(canonical(d.run(v))==(target==dead ? dead : canonical(target)) && v.back()==y+'A');
            ans.cs.push_back({w,v,eventually(w,look)});
            if (int(ans.cs.size())>=batch) {
                ans.visited=queue.keys.size();
                return ans;
            }
        }
        for (auto [x,r,y] : t.moves)
            push(d.table[i][x],j==dead ? dead : d.table[j][y],r,((a+1)<<5)|x);
        if (queue.keys.size()>=size_t(cap)) {
            ans.visited=queue.keys.size();
            return ans;
        }
    }
    ans.visited=queue.keys.size();
    ans.exhausted=true;
    return ans;
}

vector<W> compact_unsafe(const DFA& d,int limit) {
    using namespace compact;
    Paths queue(3*d.table.size());
    vector<uint8_t> seen(3*d.table.size());
    queue.append(0,0);
    seen[0]=1;
    vector<W> result;
    for (uint32_t u=0; u<queue.keys.size(); ++u) {
        auto key=queue.keys[u];
        int q=key/3, mode=key%3;
        int mask=(mode==0 ? 60 : mode==1 ? 63 : 3)&d.masks[q];
        for (int z=0; z<11; ++z) {
            if (!(mask>>z&1)) continue;
            result.push_back(queue.word(u,z));
            if (int(result.size())>=limit) return result;
        }
        for (int x=!mode; x<19; ++x) {
            int k=!mode ? (x<=9 ? 1 : x==11 ? 2 : 3) :
                  mode==1 ? (x<=9 ? 1 : 3) : (x==0 || x==11 ? 2 : 3);
            if (k==3) continue;
            auto next=3*d.table[q][x]+k;
            if (seen[next]) continue;
            seen[next]=1;
            queue.append(next,((u+1)<<5)|x);
        }
    }
    return result;
}

