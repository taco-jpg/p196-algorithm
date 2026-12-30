#include "core.hpp"

int main() {
    constexpr int last = 95;
    constexpr int horizon = 65;
    constexpr int cap = 12;
    auto actual = orbit(last);
    for (int x = 0; x < 19; ++x) {
        size_t count = 0;
        for (int a = 1; a < cap; ++a) for (int b = a+1; b <= cap; ++b) {
            bool found = false;
            for (int t=0; t<=last && !found; ++t) {
                const W& u = actual[t];
                for (int i=0; i+a<int(u.size()) && !found; ++i) {
                    if (i && u[i-1]=='a'+x) continue;
                    W smaller(a,'a'+x), larger(b,'a'+x);
                    for (bool rev : {false,true}) {
                        const auto& before = rev ? larger : smaller;
                        const auto& after = rev ? smaller : larger;
                        if (i+before.size() >= u.size() || u.compare(i,before.size(),before)) continue;
                        W v = u;
                        v.replace(i,before.size(),after);
                        ++count;
                        int d = eventually(v,horizon);
                        if (d >= 0) {
                            cout << x << ' ' << a << ' ' << b << ' ' << t << ' ' << i << ' ' << d
                                 << ' ' << rev << ' ' << u << ' ' << v << '\n';
                            found = true;
                            break;
                        }
                    }
                }
            }
        }
        cout<<"TRIALS "<<x<<' '<<count<<'\n';
    }
}
