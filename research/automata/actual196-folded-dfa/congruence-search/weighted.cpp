#include "core.hpp"

struct Record {
    W word;
    int previous;
    int operation;
    int depth;
};

static const vector<W> inputs = orbit(190);

int priority_score(const W& word) {
    int to_low = word.back() > 'F';
    int to_carry = (word.front() != 'l') + (word.back() > 'B');
    for (size_t i = 0; i + 1 < word.size(); ++i) {
        to_low += word[i] > 'j';
        to_carry += word[i] != 'a' && word[i] != 'l';
    }
    return word.size() + 4 * min(to_low, to_carry);
}

// Search for an explicit witness under a finite set of prefix equalities.
extern "C" const char* collision(const char* text, int limit, int depth, int last) {
    static thread_local string answer;
    answer.clear();
    istringstream tokens(text);
    vector<W> prefixes;
    for (W p; tokens >> p;) prefixes.push_back(p == "_" ? "" : p);
    assert(prefixes.size() % 2 == 0 && 0 <= last && last <= 190);
    vector<Record> records;
    priority_queue<tuple<int,int,int>, vector<tuple<int,int,int>>, greater<>> queue;
    unordered_map<W,int> best;
    auto push = [&](W word, int previous, int operation, int d) {
        if (word.size() > 72) return;
        auto [pos, fresh] = best.try_emplace(word, d);
        if (!fresh) {
            if (pos->second <= d) return;
            pos->second = d;
        }
        queue.emplace(2*d + priority_score(word),d,records.size());
        records.push_back({move(word),previous,operation,d});
    };
    auto substitute = [&](const W& word, int previous, int d) {
        for (int i = 0; i < int(prefixes.size()); ++i)
            if (word.starts_with(prefixes[i]))
                push(prefixes[i^1]+word.substr(prefixes[i].size()),previous,i,d);
    };
    for (int k = 0; k <= last; ++k) substitute(inputs[k],-k-1,1);
    for (int examined = 0; examined < limit && !queue.empty(); ++examined) {
        auto [score,d,i] = queue.top();
        queue.pop();
        W word = records[i].word;
        if (d != best.at(word)) continue;
        if (valid(word) && bad(word)) {
            vector<int> ops;
            int j = i;
            for (; j >= 0; j = records[j].previous) ops.push_back(records[j].operation);
            answer = to_string(-j-1);
            for (auto k = ops.rbegin(); k != ops.rend(); ++k) answer += " " + to_string(*k);
            return answer.c_str();
        }
        if (d >= depth) continue;
        if (valid(word)) push(stepword(word),i,-1,d+1);
        substitute(word,i,d+1);
    }
    return answer.c_str();
}
