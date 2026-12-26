// brute-force survival-depth profile of seam width w (all 19^w initial seams), phase 0 start
#include "n76.h"
#include <thread>
#include <atomic>
int main(int argc, char** argv) {
    int w = atoi(argv[1]);
    int nthreads = argc > 2 ? atoi(argv[2]) : 2;
    int maxd = 76;
    load_phases("phases.txt");
    // validate vs python on a few random seams is done separately
    unsigned long long total = 1; for (int i = 0; i < w; i++) total *= 19;
    vector<unsigned long long> hist(maxd + 2, 0);
    mutex mu;
    int bestd = -1; V bestQ;
    auto work = [&](int tid) {
        vector<unsigned long long> h(maxd + 2, 0);
        int bd = -1; V bq;
        V Q(w), Z;
        for (unsigned long long idx = tid; idx < total; idx += nthreads) {
            unsigned long long x = idx;
            for (int i = 0; i < w; i++) { Q[i] = x % 19; x /= 19; }
            V cur = Q; int d = 0;
            while (d < maxd) {
                if (!succ(d, cur, Z)) break;
                cur = Z; d++;
            }
            h[d]++;
            if (d > bd) { bd = d; bq = Q; }
        }
        lock_guard<mutex> g(mu);
        for (int i = 0; i <= maxd; i++) hist[i] += h[i];
        if (bd > bestd) { bestd = bd; bestQ = bq; }
    };
    vector<thread> th;
    for (int i = 0; i < nthreads; i++) th.emplace_back(work, i);
    for (auto& t : th) t.join();
    printf("w=%d total=%llu maxdepth=%d bestQ=", w, total, bestd);
    for (int v : bestQ) printf("%d ", v);
    printf("\nhist:");
    for (int i = 0; i <= maxd; i++) if (hist[i]) printf(" %d:%llu", i, hist[i]);
    printf("\n");
}
