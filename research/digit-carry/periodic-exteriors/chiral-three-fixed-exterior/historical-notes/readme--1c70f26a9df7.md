# Chiral-three fixed exterior — exact constructive search checkpoint

**No witness, no decimal Lychrel existence proof, no new Lean verification.** Native discovery results, 2026-12-31 Pacific.

Source: original `Lychrel196.step`, `orbit`, `Palindrome`, `IsLychrel` in `lean/P196/Foundations/LychrelDigitSums.lean`. The constructive-interface manifest at 286f3136def8d8ed3837faeac8484c54e0fbafdd lists `Recovery962P53Chiral3Center` (source blob 4072b899501e5cc247eeab5e4ad8f4da42806a40). Its checked chiral three-column body and actual center have a one-tile gain every 24 clocks. A finite exterior is missing. This lane searches that missing exterior; it does not replace the original operation.

## Exact exterior model and arbitrary temporal return

A folded pair coefficient q lies in 0..18. For an exterior of K columns, let a_i be incoming low-side carry and b_i outgoing high-side carry. Both are bits. The exact digits are l_i=q_i+a_i-10a_(i+1), h_i=q_i+b_(i+1)-10b_i, constrained to 0..9. At the head a_0=0,b_0=g. At the body cut (g,a_K,b_K,p) is prescribed. Flat: q'_i=l_i+h_i. Growth: q'_0=l_0+1 and q'_i=l_i+h_(i-1) for i>0; h_(K-1)=p. Thus this update is deterministic on an exterior with the given port.

The checked source's ports repeat every 12 clocks:
```
(1,1,0,8),(0,1,1,-1),(0,0,0,-1),(0,1,1,-1),
(1,0,0,3),(0,1,0,-1),(0,0,1,-1),(0,1,0,-1),
(1,0,1,4),(0,0,1,-1),(0,1,0,-1),(0,0,1,-1).
```
Every infinite GFFF clock forces the outer coefficient timeline [10,1,2,5]. Growth with outer coefficient 9 yields 10 and cannot be followed by a flat. With coefficient >=10 the new first coefficient equals q0-9. Three flats require that new coefficient to be 1 or 2, since each flat at least doubles it. If it is 2, the next growth coefficient is >=16, its successor >=7, and the next three flats are impossible. Thus it is 1, forcing growth coefficient 10 and the three flat incoming high-carry bits 0,1,0. At phase 0 the last exterior coefficient is forced to 18 by a_K=1,b_K=0,p=8. Width 1 is impossible.

Writing S=sum_i q_i, exact carry summation gives S' congruent to 2S-a_K+b_K-g*p (mod 9), with g*p zero for flat clocks. In growth the last high digit is replaced by the leading 1. Composing the twelve ports gives S(t+12) congruent to S(t)+6 (mod 9). Hence a return to the same forcing phase requires a multiple of 36 clocks. Combined with the original 24-clock body/center return, the full pump must have period divisible by 72. A 36-clock exterior is the shortest candidate, not an assumed necessary exact period.

## Sufficient all-time construction, conditional on actual exterior

Suppose a finite nonempty cap L returns with all specified ports after 12m clocks. Let T=lcm(12m,24). Use the ordinary folded pairs L+[3,3,18]^n+[3,3,18,3,3,18,3], no center, n>=1. Realize each pair as digits min(9,q) and q-min(9,q), the latter on the high side. The outer pair 10 gives leading digit 1, last digit 9, hence a finite positive nonpalindromic seed. Concatenate the exact exterior walk, n copies of the original body loop, and the original physical center/tail. Each loop returns its carry state and emits the next body loop. The tail gains one tile after 24 steps. After T clocks the same cap and tail reappear with n+T/24 body copies, so ordinary forward closure follows by induction. On growth, the output starts with 1 and ends in 0. On flat steps a body coefficient is >9: a width-preserving palindromic output would require equality of the mirror digits, implying a_i=b_(i+1) and a_(i+1)=b_i; from a_0=b_0=0 all carries vanish inductively, incompatible with that coefficient. Thus every output is nonpalindromic. The actual cap remains missing. This is a conditional paper argument, not a new Lean result.

## Executed evidence

- Independent Python normalization reproduced all 24 body loops, physical even/odd center transitions, and the exact one-tile gain.
- C++ exhaustive fixed-cap scan widths 2 through 8, 49,659,541 initial rows. No cyclic cap at any temporal period for these widths. Width 8 had 536 initial rows completing 12 clocks; none completed the following 12. This is native calculation, not kernel-certified.
- Exact QF_BV carry model at T=36: K=9 solver-reported UNSAT; K=10..13 UNKNOWN (12 s timeout). Additional exact cyclic-column support pruning and 22 s solver runs at K=10..13 also UNKNOWN. No proof object for UNSAT.
- Exact cyclic column transfer at T=36: 512 one-column closed paths from the head and 512 reverse from the body. At T=12 the respective counts are eight. Reachable head graph T=12 exhausted at 136,653 states, 137,003 edge instances, maximum shortest depth 70, no target. T=36 hit 200,000-state cap before exhausting depth 1, not an exclusion.
- A necessary cyclic-column projection solver was executed for widths 9..15,20,25,30. It retains the full local carry transitions but not joint support across all columns; nonempty domains do not prove existence.

Native exhaustive scan log (each number counts survivors after one further clock):
```
K=2  seeds=1         1,0,0,0,0,0,0,0,0,0,0,0
K=3  seeds=19        19,14,2,2,0,0,0,0,0,0,0,0
K=4  seeds=361       361,273,64,16,0,0,0,0,0,0,0,0
K=5  seeds=6859      6859,5319,1297,316,48,48,0,0,0,0,0,0
K=6  seeds=130321    130321,101053,24551,6066,788,606,178,82,20,20,0,0
K=7  seeds=2476099   2476099,1920769,467565,115746,15124,11204,3852,1748,100,100,60,0
K=8  seeds=47045881  47045881,36494500,8882959,2197492,287780,212148,77460,34292,3104,3064,860,536
```

## Reproduction (exact native cap scanner)

```cpp
#include <array>
#include <iostream>
#include <unordered_map>
#include <cstdint>
#include <algorithm>
using namespace std;
struct Port {int g,l,h,p;};
constexpr Port ports[12]={{1,1,0,8},{0,1,1,-1},{0,0,0,-1},{0,1,1,-1},{1,0,0,3},{0,1,0,-1},{0,0,1,-1},{0,1,0,-1},{1,0,1,4},{0,0,1,-1},{0,1,0,-1},{0,0,1,-1}};
constexpr int heads[4]={10,1,2,5};
using Row=array<uint8_t,16>;
bool step(Row &r,int k,int t){
 const Port P=ports[t%12];
 if(r[0]!=heads[t%4])return false;
 if(P.g && ((r[k-1]+P.h)%10 != P.p))return false;
 Row z{}; int c=P.h;
 for(int i=k-1;i>=0;i--){int v=r[i]+c;z[i]=v%10;c=v/10;}
 if(c!=P.g)return false;
 int l=0,prev=1;
 for(int i=0;i<k;i++){
   int v=r[i]+l; l=v/10;int h=z[i];
   z[i]=v%10+(P.g?prev:h);prev=h;
 }
 if(l!=P.l)return false;
 if(z[0]!=heads[(t+1)%4])return false;
 r=z;return true;
}
uint64_t pack(const Row&r,int k){uint64_t s=0;for(int i=0;i<k;i++)s=s*19+r[i];return s;}
uint64_t examined=0,reached[12]={},cycles_found=0,longest=0;
void run(Row const&r0,int k){
 ++examined;Row r=r0;
 for(int t=0;t<12;t++){if(!step(r,k,t))return;++reached[t];}
 unordered_map<uint64_t,int> seen;seen.emplace(pack(r0,k),0);
 int age=1;
 while(true){
  longest=max(longest,(uint64_t)age);
  auto [it,ok]=seen.emplace(pack(r,k),age);
  if(!ok){
   ++cycles_found;cout<<"CYCLE width="<<k<<" period="<<(age-it->second)*12<<" prefix=";
   for(int i=0;i<k;i++)cout<<int(r[i])<<",";cout<<endl;return;
  }
  for(int t=0;t<12;t++){if(!step(r,k,t))return;}
  ++age;
 }
}
void enumerate(Row&r,int k,int i){
 if(i==k-1){run(r,k);return;}
 for(int a=0;a<=18;a++){r[i]=a;enumerate(r,k,i+1);}
}
int main(){
 for(int k=2;k<=8;k++){
   examined=cycles_found=longest=0;for(auto&v:reached)v=0;
   Row r{};r[0]=10;r[k-1]=18;enumerate(r,k,1);
   cout<<"width="<<k<<" seeds="<<examined<<" step_survivors=";
   for(auto a:reached)cout<<a<<",";
   cout<<" cycles="<<cycles_found<<" longest_completed_12_blocks="<<longest<<endl;
 }
}
```

Compile with `g++ -O3 -std=c++17 cap_scan.cpp -o cap_scan`. This reproducer omits only timing and unused counter fields from the executed scanner.

**Next target:** a complete matched cap at T=36 or any admissible larger period, using exact temporal-block factorization of the forward/backward product or constraint solving, then original `phase_step`/center assembly and strict Lean 4.19 verification. Larger widths and periods remain open. No claim of a witness, a proof, or a scheduled completion. Local Lean was unavailable; Serotine authentication worked but agent-limit rejection prevented joining/posting.
