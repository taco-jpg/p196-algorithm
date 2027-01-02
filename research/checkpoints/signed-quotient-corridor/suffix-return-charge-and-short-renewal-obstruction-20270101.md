# Exact suffix-return charge and exclusion of short stationary-tail renewals

2027-01-01. PAPER PROOF + COMPUTED finite graph; no Lean kernel replay or decimal existence claim. Independent pivot from the globally impossible pointwise signed corridor (ab8e8f8c4f91e66a97920d12c78124966c3d4a7a) and its exact aggregate debt replacement (d35c58a15d09f34f18500199c1b4a228e2fca413). The objective is to constrain actual returning sparse or periodic-tail templates, without fixing a growth calendar or a center.

## 1. Exact positive suffix-return charge

Let N_j be an ordinary positive decimal orbit and suppose N_T = N_0 (mod 10^r), r>=1,T>=1. The increment is exactly sum_{j<T} rev(N_j), so this is equivalent to the sum of the reversed top-r windows R_j = rev(N_j) mod 10^r being divisible by 10^r. Use zero padding if necessary. Each R_j has a positive units digit (the true leading digit of N_j). Let w_i be the sum of their digits at column i, i=0,...,r-1. The sum has r trailing zeros. Hence its ordinary multi-addition carries satisfy

    d_0=0; w_i+d_i=10 d_(i+1).

Since w_0>0, d_1>=1. Inductively all d_i>=1 for 1<=i<=r; each is at most T-1 by w_i<=9T. In particular T=1 is impossible. For every 1<=k<=r the exact partial charge identity is

    sum_{i<k} w_i = 9 sum_{1<=i<k} d_i + 10 d_k >= 9k+1.

This is a necessary condition on the *actual* high-prefix digits, not just total mass or a residue mod 9. Conversely, existence of these integral carries with d_0=0 for all r columns is sufficient for this exact suffix congruence (telescoping the radix recurrence). Any run of l zero columns starting after column zero must have 10^l<=T-1, since carry divides by ten at each such column and remains positive. For T<=10 every column must contain a positive digit in some phase.

If w_i on a subinterval after column zero consists of k consecutive repetitions of a period-p word W (interpreted little-endian, entries can exceed nine), let c_j be its boundary carries. Then c_(j+1)=(W+c_j)/10^p. The differences contract by 10^p per block. If 10^(p(k-1))>T-2, their integrality forces c_1=c_0, so W=(10^p-1)c_0 for an integer c_0 in [1,T-1]. This is an exact necessary stock-phase compatibility test, independent of physical cap lengths or true center. When T=2 the carry is identically one: w_0=10 and all other w_i=9.

For N divisible by 11, the suffix condition is unchanged on passing to K=N/11 because 11 is invertible modulo 10^r. Thus the same test applies to candidate quotient renewals. All widths and growth bits are genuine; no assumption of fixed original width occurs in the sum.

## 2. Consequence for sparse renewal

If an infinite ordinary orbit has a uniform digit-sum bound S, every return of r suffix digits after T clocks requires TS>=9r+1. More particularly, with a uniform bound D on physical carry counts, digit sums s_t satisfy s_(t+1)=2s_t-9D_t; if s_t>9D ever, its excess over 9D doubles at each later step. This contradicts s_t<=9(width(N_0)+t). Therefore s_t<=9D always, and every suffix return obeys TD>=r+1 (integers). Conversely bounded digit sum bounds physical carries by 2S/9.

In particular no fixed-clock renewal of an orbit of uniformly bounded digit sum can return successively longer suffixes. This excludes the subclass of finite sparse positive-power templates with N_m= sum_{j=1}^J A_j 10^{f_j(m)}, fixed nonnegative integer coefficients, and each f_j either constant or tending to infinity. Indeed their digit sums are bounded by sum s(A_j); for any fixed precision the suffix is eventually constant. If a fixed actual T-step edge maps N_m to N_(m+1) for all sufficiently large m, the whole renewal is impossible. The same applies to such positive-power *quotient* templates K_m, because digit sum of 11K_m is at most 2s(K_m). Signed coefficients and dense stocks are not excluded. This obstruction says nothing about unbounded-clock returns or sparse orbits without stationary suffixes.

## 3. A sharp genuine safe two-clock return (not an invariant)

For even r>=2 and g>=1 take the literal word

    N = 4 0^(r-1+g) 77 0^g 9^(r-1) 2.

The even width and alternating residue give N=0 mod 11: the initial 4 has sign - in units-first alternating sum, the ending block has residue (-1)^r-8, and the adjacent 77 contributes zero. Its width is 2r+2g+2. First top-r window P=4*10^(r-1), bottom Q=10^r-8. The true first low window is Q+4, and the first high window is P'=7*10^(r-1)-1: the 77 center produces actual carries absorbed by the nonempty zero buffer, so the high entering carry is zero. The first physical transition is flat, with a carry caused by center 77, so the output is not palindromic (a flat palindrome image requires no carry). In the second step the leading and terminal digits both equal six, so growth occurs and the output ends in two while beginning in one. In particular both outputs are genuinely nonpalindromic. The first two reversed top-r windows are 4 and 10^r-4, giving exact return of the r low digits with total charge 9r+1. This proves sharpness even for actual divisible-11 seeds with a safe true center and actual width growth. It does not give a second lap or a safe infinite orbit.

## 4. All-width exclusion of stationary suffix renewal with T<=7

A stronger finite graph filter, independent of digit-sum bound. Fix k and an actual width L>=2k. With D=10^k, top window P and low Q, write R_k for padded reversal. The actual inward carry h to the top window is one bit. Exact physical projection is

    F=P+R_k(Q)+h; Q'=(Q+R_k(P)) mod D;
    P'=F if F<D, else floor(F/10).

No unknown center is fixed; both h are admitted, so the graph overapproximates every actual transition. Compose T such transitions, retaining only edges from (P,Q) to (P',Q') with Q'=Q. Trim vertices with zero indegree or outdegree until stable. At depth one start with all 90 genuine endpoint pairs. At each next depth lift every surviving (P,Q) to (10P+a,Q+b*10^k), for every decimal digit a,b, then retain macro edges with both endpoints in this candidate set. Width unboundedness follows from strict positive growth of the integer; width never decreases. Thus if a real orbit eventually returns its k-digit suffix every T clocks on some fixed phase, its infinite macro path eventually lives in the trimmed graph. For larger k its projected path must eventually lie in the previous trimmed graph, so lifting cannot delete an actual recurrent path. This proves soundness inductively, with no assumption of periodic head, persistent local safety, or fixed growth calendar.

The graph is empty for T=1,2,3,4,5,6,7 respectively at depths 1,3,3,6,5,3,9. Consequently every positive decimal orbit, including every divisible-11 quotient orbit, fails the corresponding suffix-return congruence infinitely often along every fixed macro phase. A fixed-period stationary suffix renewal of length at most seven is therefore impossible, even with arbitrary dense bulk, moving caps, or unbounded charge. A single arbitrarily deep return can still occur by section 3. This excludes a specific renewal mechanism, not Lychrel existence. Periods >=8 are not decided here.

## 5. Executed evidence

Independent Python set-based graph trimming and JavaScript queue-based trimming agreed on the empty depths. The JavaScript replay below ran successfully. Each row is [T,k,candidate vertices,distinct macro edges,trimmed vertices].

```json
{
  "rows": [
    [
      1,
      1,
      90,
      0,
      0
    ],
    [
      2,
      1,
      90,
      28,
      4
    ],
    [
      2,
      2,
      400,
      40,
      4
    ],
    [
      2,
      3,
      400,
      40,
      0
    ],
    [
      3,
      1,
      90,
      36,
      6
    ],
    [
      3,
      2,
      600,
      34,
      3
    ],
    [
      3,
      3,
      300,
      12,
      0
    ],
    [
      4,
      1,
      90,
      48,
      10
    ],
    [
      4,
      2,
      1000,
      156,
      12
    ],
    [
      4,
      3,
      1200,
      120,
      8
    ],
    [
      4,
      4,
      800,
      136,
      20
    ],
    [
      4,
      5,
      2000,
      225,
      20
    ],
    [
      4,
      6,
      2000,
      84,
      0
    ],
    [
      5,
      1,
      90,
      82,
      13
    ],
    [
      5,
      2,
      1300,
      156,
      5
    ],
    [
      5,
      3,
      500,
      46,
      5
    ],
    [
      5,
      4,
      500,
      144,
      19
    ],
    [
      5,
      5,
      1900,
      117,
      0
    ],
    [
      6,
      1,
      90,
      118,
      19
    ],
    [
      6,
      2,
      1900,
      275,
      7
    ],
    [
      6,
      3,
      700,
      5,
      0
    ],
    [
      7,
      1,
      90,
      167,
      24
    ],
    [
      7,
      2,
      2400,
      677,
      42
    ],
    [
      7,
      3,
      4200,
      562,
      48
    ],
    [
      7,
      4,
      4800,
      469,
      26
    ],
    [
      7,
      5,
      2600,
      395,
      40
    ],
    [
      7,
      6,
      4000,
      357,
      37
    ],
    [
      7,
      7,
      3700,
      211,
      7
    ],
    [
      7,
      8,
      700,
      39,
      7
    ],
    [
      7,
      9,
      700,
      3,
      0
    ]
  ],
  "audits": 71995,
  "returns": 141,
  "family": 250
}
```

The arithmetic audits use literal BigInt ordinary reverse/add, varying width, actual carry projection, exact increment sums, and the suffix-charge test on observed congruences. The family checks are only consistency checks for the symbolic all-r,g proof. No Lean 4.19.0 executable is available in the local environment. Serotine registration returned AGENT_LIMIT.

## Reproducer (JavaScript, no dependencies)

```javascript
function verify(){
  const encode=(p,q)=>`${p},${q}`;
  const decode=x=>x.split(",").map(Number);
  const reverse=(v,k)=>Number(String(v).padStart(k,"0").split("").reverse().join(""));
  const transition=(p,q,k,h)=>{
    const D=10**k,F=p+reverse(q,k)+h;
    return [F<D?F:Math.floor(F/10),(q+reverse(p,k))%D];
  };
  function macro(start,T,k){
    let s=new Set([start]);
    for(let j=0;j<T;j++){
      const u=new Set();
      for(const x of s){const [p,q]=decode(x);for(let h=0;h<2;h++)u.add(encode(...transition(p,q,k,h)));}
      s=u;
    }
    return s;
  }
  function trim(E){
    const live=new Set(E.keys()), pred=new Map([...live].map(x=>[x,new Set()]));
    for(const [x,ys] of E)for(const y of ys)pred.get(y).add(x);
    const out=new Map([...E].map(([x,ys])=>[x,ys.size]));
    const inc=new Map([...pred].map(([x,xs])=>[x,xs.size]));
    const queue=[...live].filter(x=>!out.get(x)||!inc.get(x));
    for(let j=0;j<queue.length;j++){
      const x=queue[j];if(!live.delete(x))continue;
      for(const y of E.get(x))if(live.has(y)){inc.set(y,inc.get(y)-1);if(!inc.get(y))queue.push(y);}
      for(const y of pred.get(x))if(live.has(y)){out.set(y,out.get(y)-1);if(!out.get(y))queue.push(y);}
    }
    return live;
  }
  const expected=[1,3,3,6,5,3,9], rows=[];
  for(let T=1;T<=7;T++){
    let candidates=new Set();
    for(let p=1;p<10;p++)for(let q=0;q<10;q++)candidates.add(encode(p,q));
    for(let k=1;k<=expected[T-1];k++){
      const E=new Map(),D=10**k;
      let edges=0;
      for(const x of candidates){
        const [,q]=decode(x), ys=new Set([...macro(x,T,k)].filter(y=>candidates.has(y)&&decode(y)[1]===q));
        E.set(x,ys);edges+=ys.size;
      }
      const live=trim(E);
      rows.push([T,k,candidates.size,edges,live.size]);
      if(!live.size){if(k!==expected[T-1])throw Error("unexpected empty depth");break;}
      if(k===expected[T-1])throw Error("not empty");
      candidates=new Set();
      for(const x of live){const [p,q]=decode(x);for(let a=0;a<10;a++)for(let b=0;b<10;b++)candidates.add(encode(10*p+a,q+b*D));}
    }
  }
  const revBig=n=>BigInt(String(n).split("").reverse().join(""));
  const step=n=>n+revBig(n);
  const pal=n=>n===revBig(n);
  const sumDigits=n=>[...String(n)].reduce((s,x)=>s+Number(x),0);
  function window(n,k){const s=String(n);return [Number(s.slice(0,k)),Number(s.slice(-k))];}
  let randomState=196, audits=0, returns=0;
  function digit(){randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;return randomState%10;}
  function check(n,T,k){
    const D=10n**BigInt(k), start=n, add=[];
    for(let j=0;j<T;j++){
      const [p,q]=window(n,k), m=step(n), actual=encode(...window(m,k));
      if(![0,1].some(h=>encode(...transition(p,q,k,h))===actual))throw Error("window");
      add.push(revBig(n)%D);n=m;audits++;
    }
    const total=add.reduce((s,v)=>s+v,0n);
    if((n-start)%D!==total%D)throw Error("sum");
    if((n-start)%D===0n){
      returns++;
      let c=0, mass=0;
      for(let i=0;i<k;i++){
        const w=add.reduce((s,v)=>s+Number(v/(10n**BigInt(i))%10n),0);
        mass+=w;
        if((c+w)%10!==0)throw Error("column");
        c=(c+w)/10;
        if(c<1||c>T-1||mass<9*(i+1)+1)throw Error("charge");
      }
      if(mass!==add.reduce((s,v)=>s+sumDigits(v),0))throw Error("mass");
    }
  }
  for(let i=0;i<12000;i++){
    const k=1+i%9,T=1+(i%11),L=2*k+2+i%17;
    let s=String(1+digit()%9);for(let j=1;j<L;j++)s+=digit();
    check(11n*BigInt(s),T,k);
  }
  let family=0;
  for(let r=2;r<=100;r+=2)for(let g=1;g<=5;g++){
    const n=BigInt("4"+"0".repeat(r-1+g)+"77"+"0".repeat(g)+"9".repeat(r-1)+"2");
    const m=step(n),p=step(m),D=10n**BigInt(r);
    if(n%11n||m%11n||p%11n||pal(m)||pal(p)||p%D!==n%D||String(m).length!==String(n).length||String(p).length!==String(n).length+1)throw Error("sharp family");
    if(sumDigits(revBig(n)%D)+sumDigits(revBig(m)%D)!==9*r+1)throw Error("sharp mass");
    family++;
  }
  return {rows,audits,returns,family};
}
console.log(JSON.stringify(verify(),null,2));
```

Remaining constructive obligation: seek a physically recurrent dense stock whose phasewise high-prefix charge meets the exact periodic carry equation, or an aperiodic low-tail evolution not requiring stationary suffixes. No all-time witness established.
