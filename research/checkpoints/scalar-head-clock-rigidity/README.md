# True-head clock rigidity and scalar-tail front renewal (2026-12-31)

Status: exact elementary arithmetic and reproducible finite-state calculation; NOT a Lean-kernel receipt and NOT an existence proof. No change to reverse-and-add. No SMT, no fixed spatial width, no branch creation. This is distinct from the T24 synthesis lane.

## 1. True-head potentials, including nonperiodic clocks

Let q in 1..18 be the sum of the actual leading and terminal digits of a positive decimal word with at least two digits, and h in {0,1} the carry entering its most significant column. The units carry is zero. Write g=floor((q+h)/10). The new outer pair sum is exactly

    F (g=0): q' = 2q+h
    G (g=1): q' = (q mod 10)+1.

The second expression uses the actual new leading digit 1 and the actual units digit q mod 10. Define P(q)=-floor(log2(q)) and Q on q=1,...,18 by

    P = [0,-1,-1,-2,-2,-2,-2,-3,-3,-3,-3,-3,-3,-3,-3,-4,-4,-4]
    Q = [-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0].

For every q,h, 4g-1 >= P(q')-P(q) and 1-2g >= Q(q')-Q(q). These are 36 elementary cases, independently replayable below. For P, every F is tight (binary length increases exactly one), and the only tight G is 10->1. Hence the only nonempty closed tight cycle is 10->1->2->5->10, i.e. GFFF. The Q-tight cycles are 17->8->17 and 18->9->18, i.e. GF. Other tight edges form acyclic paths between or outside these cycles. Thus for any physical, even nonstationary head of T clocks, with G actual length increases,

    T-4 <= 4G,    2G <= T+3.

For a closed outer pair, T <= 4G and 2G <= T; equality on either side forces the corresponding extreme calendar up to rotation, regardless of the deeper head. These are necessary, not sufficient physical conditions.

For a stationary raw folded head of width K followed by homogeneous centered digits d in {3,6}, after T even clocks the center returns to its phase and its length increases by G. Since the digit-sum change is dG, and reverse-add doubles the residue modulo 9, if 6 divides T then dG=0 mod 9. Consequently a stationary T12 scalar head must have G=3 or G=6, forcing GFFF^3 or GF^6 respectively. This derives the calendars from integer charge and actual leading/terminal arithmetic without enumerating cap widths or temporal schedules. T6 likewise forces GF^3. For T24 the options are G=6 (GFFF), G=9 (interior variable clock), or G=12 (GF); this does not exclude longer-period interior caps on either extreme calendar.

## 2. Exact scalar-front arithmetic, with a productive nonadvancing GFFF contact

Write the homogeneous digit as d=3+3c with c in {0,1}; the raw folded sum is s=2d=6+6c, and the next homogeneous digit is e=6-3c. At the innermost anomalous raw column q != s, let a be the actual low carry entering from the exterior, b=floor((q+a)/10), L=(q+a) mod 10, H=(q+c) mod 10. The high incoming carry is c because the homogeneous stock resets carries. At the next inner column the low digit is e+b-c and high digit e. A flat clock therefore gives next inner raw sum 2e+b-c; a growth clock gives e+b-c+H by the actual one-digit high shift. All subsequent raw sums are 2e.

For F, if b!=c the last anomaly advances one; otherwise L+H cannot equal 2e for q!=s. Thus F never retreats the raw front. For G, failure to advance is exactly H+b-c=e, whose only solutions are q=15 (c=0), or q=3 (c=1), independent of a. These are deviations +9 and -9. Retreat is possible in those exceptional cases if the new raw sum at the old front also equals 2e.

In particular the following exact four-clock terminal contact needs zero net raw-front displacement (last raw column stays in the same location):

| phase c | q | clock | a | b | L | H | next q |
|---|---:|---|---:|---:|---:|---:|---:|
|1|3|G|0|0|3|4|5|
|0|5|F|0|0|5|5|10|
|1|10|F|0|1|0|1|1|
|0|1|F|1|0|2|1|3|

On the G clock the previous exterior high digit must be 2 (or a=1,L=4, previous high digit 1). The first inner output pair is then (2,4), with raw sum 6, not a matched digit pair; its following F heals it. The calculation is a local contact only, not a true head and not a full safety certificate. It shows why a signed-radix raw defect can remain stationary even though a growth clock transports one high digit inward.

## 3. Exact sufficient reduction for a genuinely nonstationary head

Take a finite raw head followed by an infinite constant raw scalar s_t alternating 6 and 12. Compute the actual high carries from the uniform inward carry c_t backwards, and actual low carries from zero outwards-to-inwards. Choose the clock from the actual high overflow at the head, not a prescribed word. Update each raw sum by L_i+H_i (F), or L_i+H_(i-1) (G), with H_(-1)=1. Trim trailing scalar raw sums. Let r_t be the number of raw columns up to and including the innermost defect (zero if none), and G_t the cumulative actual growth.

If there is a finite B such that 2r_t-G_t <= B for every t, then a finite seed of length L_0 >= B+2, with this raw head and matched homogeneous center, reproduces the half-infinite transfer for all clocks. Indeed L_t=L_0+G_t >= 2r_t+2, so there is at least one full scalar pair beyond every defect. That pair resets the low carry to c_t. The true even center has matching carries; the true odd center adds d_t+d_t+c_t and emits d_(t+1) with carry c_t. On a growth clock the actual new center (even to odd) or center pair (odd to even) uses the last scalar high digit d_(t+1), and the odd center output if present. Inductively the raw transfer agrees with the finite integer. This is valid for any variable clock and growing head, not just a periodic head. At t=0 choose actual digit pairs realizing the raw head and a positive leading digit; at each t>=1 the actual emitted digit pairs, not merely raw sums, must have an unequal pair. An odd raw sum anywhere is sufficient but not necessary. A uniform bound on 2r_t-G_t together with that all-time safety condition would construct a genuine positive finite Lychrel. Neither condition has yet been proved for a single true head. In particular the local contact in section 2 does not establish this bound.

## 4. All-width stationary T12 transfer

A cut state consists of the time-vector of low entering carry a, high outgoing carry h, and, on G clocks only, previous high emitted digit delta. At the true head a=0, h=g, delta=1. At each spatial column choose q_0 in 0..18 (1..18 at the first column), then for each clock choose high inward carry c in {0,1} satisfying floor((q+c)/10)=h. Compute b,L,H as above. Temporal recurrence q_next=L+H (F) or L+delta (G) determines the next q uniquely; require q_T=q_0. The next cut state is (b,c,H on G clocks). The homogeneous target has a=h=c_t and delta=e_t on G clocks. This transfer is exact for a stationary folded cap, and reachability closure covers arbitrary finite widths. It does not cover temporal periods longer than T12, moving cuts, or nonstationary caps.

Both phases and both necessary T12 calendars exhausted without a connection:

    100010001000: 136653 states (including distinguished initial), 137003 edges, max BFS depth 70
    101010101010: 641 states (including distinguished initial), 640 edges, max BFS depth 2
    T6 GF^3: 33 states, 32 edges, max BFS depth 2

The graph is a finite over-approximation of physically realizable caps (e.g. interior raw sums may be zero); absence of a path is therefore sufficient for this narrowly scoped exclusion. The head-specific first-column condition is distinguished from interior cut states. These are computational arithmetic results, not kernel-checked Lean results.

### Replay for head potentials and front exception

```python
P=[0,-1,-1,-2,-2,-2,-2,-3,-3,-3,-3,-3,-3,-3,-3,-4,-4,-4]
Q=[-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0]
for q in range(1,19):
    for h in (0,1):
        g=(q+h)//10
        r=q%10+1 if g else 2*q+h
        assert 4*g-1>=P[r-1]-P[q-1]
        assert 1-2*g>=Q[r-1]-Q[q-1]
        if g and 4*g-1==P[r-1]-P[q-1]:
            assert (q,r)==(10,1)
for c in (0,1):
    s,e=6+6*c,6-3*c
    for q in range(19):
        if q==s: continue
        for a in (0,1):
            b,L=divmod(q+a,10)
            H=(q+c)%10
            if b==c: assert L+H!=2*e
            assert (H+b-c==e)==(q==(3 if c else 15))
```

### C++17 exact reachability replay

Compile with g++ -std=c++17 -O3; run with 100010001000 and 101010101010, and optionally 101010. The word packing is used only with lengths up to 12 here. A limit result is not an exhaustion result.

```cpp
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
struct Search {
 int T; vector<int> g,ix; U start=0,target[2]; vector<array<int,3>> in;
 bool head; vector<pair<U,U>> out;
 int a(U s,int t){return (s>>(2*t))&1;}
 int h(U s,int t){return (s>>(2*t+1))&1;}
 int d(U s,int t){return (s>>(2*T+4*ix[t]))&15;}
 U pack(int t,int b,int hi,int H){
   return (U(b)|(U(hi)<<1))<<(2*t) | (g[t] ? U(H)<<(2*T+4*ix[t]):0);
 }
 Search(string cal):T(cal.size()),g(T),ix(T,-1),in(T){
   assert(T<=12 && T%2==0);
   int k=0;
   for(int t=0;t<T;t++){g[t]=cal[t]=='1';if(g[t])ix[t]=k++;start|=pack(t,0,g[t],1);}
   assert(2*T+4*k<=64);
   for(int p=0;p<2;p++){target[p]=0;for(int t=0;t<T;t++){
      int c=(p+t)%2; target[p]|=pack(t,c,c,6-3*c);
   }}
 }
 void dfs(int t,int x,int x0,U ns,U qw){
   if(t==T){if(x==x0)out.emplace_back(ns,qw);return;}
   auto [lo,hi,delay]=in[t]; int b=(x+lo)/10,L=(x+lo)%10;
   for(int c=0;c<=1;c++){
      int H=(x+c)%10;if((x+c)/10!=hi)continue;
      int x1=L+(g[t]?delay:H);
      if(x1>18 || (head && x1==0))continue;
      dfs(t+1,x1,x0,ns|pack(t,b,c,H),qw|(U(x)<<(5*t)));
   }
 }
 vector<pair<U,U>> edges(U s,bool hd){
   head=hd;out.clear();
   for(int t=0;t<T;t++)in[t]={a(s,t),h(s,t),g[t]?d(s,t):0};
   for(int x=hd?1:0;x<=18;x++)dfs(0,x,x,0,0);
   sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;
 }
 int run(size_t limit){
   struct N{U state,q;int parent,depth;};
   vector<N> nodes{{start,0,-1,0}}; unordered_map<U,int> seen;
   // The distinguished first-column state is NOT inserted into interior seen.
   size_t ec=0;int md=0;
   for(size_t i=0;i<nodes.size();i++){
     auto n=nodes[i];md=max(md,n.depth);
     for(auto [s,qw]:edges(n.state,i==0)){
       ec++;
       if(s==target[0]||s==target[1]){
         cout<<"FOUND width "<<n.depth+1<<" phase "<<(s==target[0]?0:1)<<"\n";
         vector<U> p{qw};int k=i;while(k){p.push_back(nodes[k].q);k=nodes[k].parent;}
         reverse(p.begin(),p.end());for(U w:p){for(int t=0;t<T;t++)cout<<((w>>(5*t))&31)<<",";cout<<"\n";}
         return 1;
       }
       if(!seen.count(s)){seen[s]=nodes.size();nodes.push_back({s,qw,(int)i,n.depth+1});
          if(nodes.size()>=limit){cout<<"LIMIT\n";return 2;}}
     }
   }
   cout<<"EXHAUSTED states="<<nodes.size()<<" edges="<<ec<<" depth="<<md<<"\n";return 0;
 }
};
int main(int argc,char**argv){
 string s=argc>1?argv[1]:"100010001000";Search x(s);
 return x.run(argc>2?stoull(argv[2]):2000000);
}
```

Next constructive target: prove an invariant bounding 2r_t-G_t for an actual head by coordinating exceptional +/-9 front cancellations with the interior-growth regime of the head clock. A stationary GFFF contact cannot close in the primitive T12 transfer; seek nonstationary drift or larger temporal multipliers, and do not confuse raw-scalar restoration with matched output digits or all-time palindrome avoidance.
