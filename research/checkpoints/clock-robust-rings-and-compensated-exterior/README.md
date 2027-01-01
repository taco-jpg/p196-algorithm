# Clock-robust small rings and compensated physical exterior

Status: exact arithmetic graph computations in C++17, not a Lean kernel result and not a decimal Lychrel construction. Original source semantics: `lean/P196/FoldedCarryTransducer/Definitions.lean`. The results below concern periodic local bodies; none alone asserts a finite head and actual center compatible with all clocks.

## All-clock-safe cyclic bodies, periods 1 through 6

A ring q of p coefficients in 0..18 is called safe for both clocks when some coefficient is >9 and some coefficient is neither 0 nor 11. The low and high cyclic carries are fixed uniquely whenever q is not all 9: a non-nine resets the carry independently of the entering bit. Let x_i=(q_i+l_i)%10 and y_i=(q_i+h_{i+1})%10. Its exact cyclic F image is x_i+y_i, G image x_i+y_{i-1}. All-nine is unsafe, so its possible carry ambiguity does not affect the fixed point.

Enumerate all 19^p rings, then repeatedly delete any unsafe ring or any ring with either successor outside the surviving set. This monotone finite elimination yields precisely the greatest subset closed under both clocks and contained in the two-clock safety set. Asynchronous deletion is sound: no member of a closed safe set can ever be deleted.

Completed runs:
```
p       1  2  3  4  5  6
count   1  1 55  1  1 55
```
An independent Python set comparison of the printed survivors against the explicit expected family passed for every p: all 18, plus when 3 divides p the repeated 54 permutations of (a,9,18-a), 0<=a<=8. No other safe-under-every-calendar body of these periods exists. This is not an exclusion of calendar-specific rings or larger periods.

### Reproduction: exact C++17 enumeration

```cpp
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int p=atoi(argv[1]),N=1;
 for(int i=0;i<p;i++)N*=19;
 vector<int> F(N),G(N);vector<unsigned char> ok(N,1);
 vector<int> q(p),lo(p),hi(p);int pw[12]={1};
 for(int i=1;i<=p;i++)pw[i]=19*pw[i-1];
 for(int x=0;x<N;x++){
  int a=x,j0=-1;bool h=0,z=0;
  for(int j=0;j<p;j++){q[j]=a%19;a/=19;if(q[j]!=9)j0=j;
   h|=q[j]>9;z|=q[j]!=0&&q[j]!=11;}
  ok[x]=h&&z;if(j0<0){F[x]=G[x]=x;continue;}
  int c=q[j0]>9;
  for(int i=1;i<=p;i++){int j=(j0+i)%p;lo[j]=(q[j]+c)%10;c=(q[j]+c)/10;}
  c=q[j0]>9;
  for(int i=1;i<=p;i++){int j=(j0-i+p)%p;hi[j]=(q[j]+c)%10;c=(q[j]+c)/10;}
  int f=0,g=0;
  for(int j=0;j<p;j++){f+=pw[j]*(lo[j]+hi[j]);g+=pw[j]*(lo[j]+hi[(j+p-1)%p]);}
  F[x]=f;G[x]=g;
 }
 for(;;){int d=0;for(int x=0;x<N;x++)if(ok[x]&&(!ok[F[x]]||!ok[G[x]])){ok[x]=0;d++;}if(!d)break;}
 int n=0;for(int x=0;x<N;x++)if(ok[x]){
  n++;int a=x;for(int i=0;i<p;i++){cout<<a%19<<",";a/=19;}cout<<"\n";
 }cerr<<"p="<<p<<" robust="<<n<<"\n";
}
```

## Fixed-cut exact-port obstruction for every p

Assume a genuinely exterior-matched pure periodic body at the fixed absolute head cut, with no finite cap. In every phase require the cyclic low port l_0=0 to equal the physical initial low port. The high cyclic carries and, in G, the delay must also match the physical initial port.

Define A=Sum_{i=0}^{p-1} q_i 10^i and M=10^p-1. Cyclic carry telescoping gives X=Sum x_i 10^i=A-M*l_0. Thus if l_0=0, A=X<=M. Under F or G, A'=X+Z, where Z is the low-oriented integer formed by the high emitted digits in their exact unshifted or shifted order. Safety forces Z>0: if all y_i=0, the cyclic equations q_i+h_{i+1}=10h_i imply either all high carries zero and all q=0, or all high carries one and all q=9. Both are unsafe. Consequently A'>A at every matched safe clock, yet A<=M at every phase. No all-time pure exact-port-matched body exists for any p or calendar. This proof does not require temporal periodicity.

## The essential compensated case

It would be incorrect to extend that theorem to every pure-body physical continuation merely by requiring cyclic l_0=0. A growth step can compensate an initial carry mismatch in the first emitted coefficient.

For a periodic body, actual high port equals the cyclic high port g because the body contains a non-nine. Under F, matching the actual first emission requires l_0=0. Under G, the actual first emission is q_0 mod 10 + 1, while the cyclic first emission is (q_0+l_0) mod 10 + y_{p-1}. There are exactly two ways to match:

* l_0=0 and y_{p-1}=1. This forces q_{p-1}=0, as q_{p-1}=10 would give l_0=1.
* l_0=1, q_0!=9 and y_{p-1}=0. Here q_{p-1}=9, q_0>=10. The physical and cyclic low carries agree after processing q_0, so this compensation is genuinely sufficient for agreement of all subsequent pair emissions in the semi-infinite body.

The second case removes the preceding strict-increase argument: A'=A-M+Z. In any recurrent pure-head cycle at least one compensated state is necessary, by the fixed-cut theorem. Its first coefficient lies in 10..18, its last coefficient is 9, and its cyclic low port is 1. Restrict to the 9*19^(p-2) possible roots (p>=2) and follow the exact deterministic exterior until invalid or until the next compensated state. A cycle of this induced return is equivalent to a recurrent pure-head cycle. Without another compensated state the strict-increase proof ensures eventual exit from the matched safe set.

Exhaustive complete runs with both forms of physical emission matching found zero recurrent pure-head cycles for p=1..6. A separate induced-return enumeration for p=7 completed:
```
p=7 seeds=22284891 returns=68662 cycles=0
```
Here 'returns' is the number of valid induced successor edges visited, not the number of distinct head states or full physical finite seeds. The safety condition requires both witnesses at every phase, so a clock-specific safe body that does not have both witnesses is outside this search.

### Reproduction: compensated return enumeration (p>=2, tested p=7)

```cpp
#include <bits/stdc++.h>
using namespace std;
int p,P;vector<uint64_t> pw;vector<unsigned char> st;int q[16],lo[16],hi[16];
uint64_t step(uint64_t x,bool &comp){
 uint64_t a=x;int j0=-1;bool hsafe=0,zsafe=0;
 for(int j=0;j<p;j++){q[j]=a%19;a/=19;if(q[j]!=9)j0=j;hsafe|=q[j]>9;zsafe|=q[j]!=0&&q[j]!=11;}
 if(!q[0]||!hsafe||!zsafe||j0<0)return UINT64_MAX;
 int l=q[j0]>9,g=0;
 for(int j=0;j<p;j++)if(q[j]!=9){g=q[j]>9;break;}
 if(!g&&l)return UINT64_MAX;
 if(g){int d=(q[p-1]+g)%10;if((q[0]+l)%10+d!=q[0]%10+1||(l&&q[0]==9))return UINT64_MAX;}
 comp=l;int c=l;
 for(int j=0;j<p;j++){lo[j]=(q[j]+c)%10;c=(q[j]+c)/10;}
 c=g;for(int j=p-1;j>=0;j--){hi[j]=(q[j]+c)%10;c=(q[j]+c)/10;}
 uint64_t y=0;for(int j=0;j<p;j++)y+=pw[j]*(lo[j]+hi[(j+p-g)%p]);return y;
}
uint64_t encode(int i){return (i/9)*19ULL+10+i%9+9*pw[p-1];}
int decode(uint64_t x){return ((x/pw[1])%pw[p-2])*9+(x%19-10);}
int main(int argc,char**argv){
 p=atoi(argv[1]);pw={1};for(int j=0;j<p;j++)pw.push_back(19*pw.back());
 P=pw[p-2]*9;st.resize(P);int cycles=0;long long passed=0;
 for(int i=0;i<P;i++)if(!st[i]){
  vector<int> path;int j=i;
  while(j>=0&&!st[j]){
   st[j]=1;path.push_back(j);uint64_t x=encode(j);bool c=0;auto y=step(x,c);
   if(y==UINT64_MAX||!c){j=-1;break;}int steps=0;
   for(;;){auto z=step(y,c);if(z==UINT64_MAX){j=-1;break;}
    if(c){++passed;j=decode(y);assert(encode(j)==y);break;}
    y=z;if(++steps>1000000){cerr<<"TIME LIMIT IN ORBIT\n";return 2;}
   }
  }
  if(j>=0&&st[j]==1){++cycles;cout<<"CYCLE "<<j<<" in "<<path.size()<<"\n";}
  for(int k:path)st[k]=2;
 }
 cerr<<"p="<<p<<" seeds="<<P<<" returns="<<passed<<" cycles="<<cycles<<"\n";
}
```

## Why a fixed ternary heterogeneous mosaic does not immediately repair a seam

Consider a doubly infinite ternary support with q_{3i}=a_i in 0..8, q_{3i+1}=9, q_{3i+2}=b_i in 10..18, alternating non-nine signs. A flat step produces (2a_i+2,9,2b_i-20); whenever the alternating low/high support is retained, the sum of a complementary opposite-sign pair is transformed by s -> 2s-18. A growth step produces

    (a_i+b_{i-1}-9, a_i+10, b_i-10).

If the same ternary support class is retained up to rotation and swapping signs, the first coordinate must be 9, forcing a_i+b_{i-1}=18. The adjacent opposite-sign pair of the new body has sum a_i+b_i. A second growth step, even after any number of F steps retaining this sign support, forces that pair sum to be 18, because the affine F map has unique preimage 18 for 18. Thus a_i+b_i=18 as well. These two conditions force the amplitudes constant across the connected mosaic. The high-first orientation has the identical complementary-pair argument with the signs reversed. For finite intervals the implication applies to interior tiles for which all the required neighboring columns remain within the support. This is a restriction on exact fixed ternary support, not on moving phase slips, altered support, or more general bodies.

## Additional bounded explorations

* Sharp splices of each ordered pair of distinct robust p3 profiles (2862 roots) were evolved under F,G alternating for up to 100 clocks, using periodic left/right padding and exact two-sided carries. No recurrent translating finite splice was found. Some backgrounds can merge; this is not a proof that no traveling interface exists.
* A separate semi-infinite head-driven search over all 55 robust p3/uniform profiles and two-column exterior prefixes, allowing actual clock choice and growing canonical cap, found no cycle within cap 40 and time 300. The run counted 16588 uncached starting trajectories, 9839 cap escapes, no time-limit trajectories, and zero cycle states. This is a bounded exploration only.
* The [terminal-18 erosion proof](../terminal-eighteen-erosion/README.md) explains why the uniform stock cannot be a continuously nonempty actual terminal reservoir forever, despite its ring robustness.

The next productive target requires actual defect fronts, stock rebirth, or bodies with genuinely changing support. No full original finite-seed checker was passed in this checkpoint.
