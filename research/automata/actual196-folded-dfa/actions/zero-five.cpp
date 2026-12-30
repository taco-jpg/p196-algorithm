#include "core.hpp"

struct Exchange {int time; W original, changed; size_t previous;};
struct Pending {W word; size_t history;};
constexpr size_t none = size_t(-1);

int main() {
    constexpr int last = 95;
    constexpr int horizon = 64;
    constexpr size_t width = 4000;
    auto orbit0 = orbit(last);
    vector<Exchange> history;
    vector<Pending> current;
    size_t tested = 0;
    for (int t = 0; t <= last; ++t) {
        current.insert(current.begin(), {orbit0[t], none});
        vector<Pending> next;
        unordered_set<W> seen;
        for (const auto& item : current) {
            const auto& u = item.word;
            W v = u;
            for (int i = 0; i+1 < int(u.size()); ++i) {
                if (u[i] != 'a' && u[i] != 'f') continue;
                if (!i && u[i] == 'f') continue;
                v[i] = u[i] == 'a' ? 'f' : 'a';
                ++tested;
                int d = eventually(v,horizon);
                if (d >= 0) {
                    vector<Exchange> result{{t,u,v,item.history}};
                    for (size_t j=item.history; j!=none; j=history[j].previous) result.push_back(history[j]);
                    reverse(result.begin(),result.end());
                    cout << "FOUND " << tested << ' ' << t << ' ' << d << '\n';
                    for (const auto& link:result) cout << link.time << ' ' << link.original << ' ' << link.changed << '\n';
                    return 0;
                }
                W y = stepword(v);
                if (seen.insert(y).second) {
                    next.push_back({y, history.size()});
                    history.push_back({t,u,v,item.history});
                }
                v[i] = u[i];
            }
            if (item.history != none) {
                W y = stepword(u);
                if (seen.insert(y).second) next.push_back({y,item.history});
            }
        }
        if (next.size() > width) next.resize(width);
        current = move(next);
    }
    cout << "BOUNDED " << tested << '\n';
}
