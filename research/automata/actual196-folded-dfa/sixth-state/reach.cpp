#include "core.hpp"

struct Record {
    W word;
    int previous;
    int operation;
    int depth;
};

const vector<W> inputs = orbit(190);
thread_local vector<Record> queue_nodes;
thread_local unordered_set<W> visited;
thread_local string answer;

// Each call tests the joint hypothesis that the listed pairs reach equal states.
extern "C" const char* collision(const char* text, int limit, int depth, int last) {
    istringstream tokens(text);
    vector<W> prefixes;
    W prefix;
    while(tokens>>prefix) prefixes.emplace_back(prefix=="_"?"":prefix);
    assert(prefixes.size()%2==0 && last<=190);
    queue_nodes.clear();
    visited.clear();
    answer.clear();
    auto add = [&](W word, int prev, int op, int d) {
        if (word.size()>56 || !visited.insert(word).second) return;
        queue_nodes.push_back({move(word),prev,op,d});
    };
    for(int k=0;k<=last;k++) {
        const auto& w=inputs[k];
        for(int i=0;i<int(prefixes.size());i++) {
            if(w.starts_with(prefixes[i])) add(prefixes[i^1]+w.substr(prefixes[i].size()),-k-1,i,1);
        }
    }
    for (int n=0;n<int(queue_nodes.size()) && n<limit;n++) {
        const auto& item=queue_nodes[n];
        W w=item.word;
        int d=item.depth;
        bool ready=valid(w);
        if(ready && bad(w)) {
            vector<int> ops;
            int k=n;
            while(k>=0) {
                ops.push_back(queue_nodes[k].operation);
                k=queue_nodes[k].previous;
            }
            answer=to_string(-k-1);
            for(auto it=ops.rbegin();it!=ops.rend();it++) answer+=" "+to_string(*it);
            return answer.c_str();
        }
        if(d>=depth) continue;
        if(ready) add(stepword(w),n,-1,d+1);
        for(int i=0;i<int(prefixes.size());i++) {
            if(w.starts_with(prefixes[i])) add(prefixes[i^1]+w.substr(prefixes[i].size()),n,i,d+1);
        }
    }
    return answer.c_str();
}
