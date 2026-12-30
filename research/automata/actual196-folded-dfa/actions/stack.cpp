#include "automata.hpp"
#include "terminals.hpp"

using Stack = vector<int>;

// Finite memory for unmatched symbols. On overflow retain the newest entries.
Stack update(Stack s, int x, int capacity, int partition, int cancellation) {
    int label;
    switch (partition) {
        case 0: label = x < 9 ? 0 : x == 9 ? 1 : 2; break;
        case 1: label = x % 3; break;
        case 2: label = x / 5; break;
        case 3: label = (x % 2) + 2*(x >= 10); break;
        default: throw runtime_error("unknown partition");
    }
    if (!s.empty()) {
        int top = s.back();
        bool match;
        switch (cancellation) {
            case 0: match = top == label; break;
            case 1: match = (top + label) == (partition < 2 ? 2 : 3); break;
            case 2: match = label == 0; break;
            case 3: match = top > label; break;
            default: throw runtime_error("unknown cancellation");
        }
        if (match) {
            s.pop_back();
            return s;
        }
    }
    if (int(s.size()) == capacity) s.erase(s.begin());
    s.push_back(label);
    return s;
}

DFA stack_table(int capacity, int partition, int cancellation) {
    vector<Stack> states;
    map<Stack,int> ids;
    auto intern = [&](const Stack& s) {
        auto [it, added] = ids.emplace(s, states.size());
        if (added) states.push_back(s);
        return it->second;
    };
    intern({});
    DFA d;
    for (size_t i=0; i<states.size(); ++i) {
        Row row;
        for (int x=0; x<19; ++x) row[x] = intern(update(states[i],x,capacity,partition,cancellation));
        d.table.push_back(row);
        d.masks.push_back(0);
    }
    return d;
}

int main() {
    auto actual = orbit(800);
    auto negative = quickneg(3,96);
    vector<DFA> filters(1);
    for (int d=1; d<=3; ++d) filters.push_back(safe_prefix(d));
    for (int capacity=1; capacity<=7; ++capacity) for (int partition=0; partition<4; ++partition)
    for (int cancellation=0; cancellation<4; ++cancellation) {
        auto d = stack_table(capacity,partition,cancellation);
        for (int f=0; f<=3; ++f) {
            cout << capacity << ' ' << partition << ' ' << cancellation << ' ' << f << ' ';
            try {
                DFA trial = f ? meet(d,filters[f],550000) : d;
                cout << trial.table.size() << ' ';
                auto proof = solve_terminals(trial,actual,negative,actual.size(),400000);
                if (proof.t>=0) prove(trial,proof,actual);
                if (proof.t==-1) {
                    assert(trial.accept("hK") && unsafe(trial,1).empty());
                    string tag = to_string(capacity)+"-"+to_string(partition)+"-"+to_string(cancellation)+"-"+to_string(f);
                    ofstream out("candidate-"+tag+".dfa");
                    trial.dump(out);
                }
                proof.dump(cout);
            } catch (const runtime_error& error) {
                cout << "LIMIT " << error.what() << '\n';
            }
        }
    }
}
