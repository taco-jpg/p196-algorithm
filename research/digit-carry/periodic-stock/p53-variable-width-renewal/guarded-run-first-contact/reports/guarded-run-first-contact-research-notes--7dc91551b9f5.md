# Guarded run demotion and P53 first-contact reduction — 2027-01-01

Status: paper-level conditional criterion and executed Python/JavaScript checks, NOT Lean-checked and NOT a decimal Lychrel proof. Intake main af14fb3c7054bcb6ff1b52f5a542acd1e5edd05e, original LychrelDigitSums.lean and requested terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d reviewed. No accepted existence witness. No change to the original definitions.

## Exact physical run branches

For folded maximal run (a,l), with true low/high incoming carry computed from the whole row and actual middle digit, the carry function on {0,1} is constant or identity and hence idempotent. Denote the first/subsequent emitted low digits lf,lb and first/subsequent emitted high digits (traversed from center outward) hl,hb. Low outside-in digits are lf,lb^(l-1); high outside-in are hb^(l-1),hl. For F: l=1 emits lf+hl, l>=2 emits lf+hb,(lb+hb)^(l-2),lb+hl; guard classes are =1,=2,>=3. For G: emit lf+p,(lb+hb)^(l-1), p the preceding high digit, initially the actual leading 1; guard classes =1,>=2. After last run on G, old even becomes actual odd center p; old odd emits old actual center digit plus p as a new pair and becomes even. F uses the actual emitted old center. Adjacent equal outputs merge. Safety is the original exact next-palindrome criterion: F needs some raw coefficient >=10; G needs head !=11 or some raw coefficient outside {0,11}. Every guard branch is uniform over arbitrary lengths. Equality branches may demote stocks rather than force minimum reserve. All output length expressions are copy-free subset sums plus integer offsets.

## Exact perpetual-macro criterion

For any fixed physically safe returning run skeleton with positive growth, compose the guarded length maps to T(x)=Ax+b, where A is square, each column zero or one unit. Intermediate guards are subset-sum equality or lower bounds (include x_i>=1). In its partial functional digraph, all surviving paths enter a cycle after n=dimension steps. Let P be the lcm of cycle lengths (1 if none). A^(t+P)=A^t for t>=n. Thus T^(t+P)(x)-T^t(x)=sum_{j=t}^{t+P-1}A^j b is constant for t>=n, independent of x. For each guard, test zero increment for equality and nonnegative increment for lower bounds, and test the guard on T^t(x) for t=0,...,n+P-1. This is necessary and sufficient for indefinite repetition of that exact branch sequence, even with demotions and transient variables. A positive actual witness is the first ordinary successor of a canonical realization of the initial folded word. Equalities bound participating variables; free variables may all be increased to a common value at least every lower-bound RHS and 1. Enumerating only the derived finite bounds decides the reduced system exactly. On a single physical path, the subset supports are laminar (merge/delete only), allowing an exact inclusion-tree interval feasibility test. This replaces immediate componentwise self-cover and permanent stock promotion by a more general arithmetic progression test. A variable switching macro is not covered by this fixed-macro criterion.

## Exact P53 first-contact reduction

Source: P53PureDoubleSplit.lean blob 4e72bb7576c9309509328a6259682b77e25ebdc3, shape3. Actual middle digit 9 (raw center 18), six stocks (9,18,9,0,9,18) between literal walls. The uncontacted (FFFG)^6 branch returns all literal walls and true center with six actual growth clocks and length delta (+6,-6,+6,-6,+6,-3). Its accumulated branch guards on actual lengths L are L >= (4,8,4,8,4,5) componentwise. The finite literal replay below verifies these facts exactly symbolically, with no fixed stock-length cap. All 24 steps are safe. For original L >= (8,4,5,5,5,7), jump h=max(0,1+min(floor((L[1]-8)/6),floor((L[3]-8)/6),floor((L[5]-5)/3))) blocks (zero-based), giving L+h*delta. Growing coordinates never violate lower guards. At least one of L[1],L[3] then belongs to 2..7 or L[5] to 2..4; positivity holds. This is a complete reduction of the original family to 15 first-contact strata, other stocks arbitrary subject to reachability. It does not assert any stratum is invariant or exclude all possible continuations. The uncontacted branch itself must deplete.

## Execution

Full Python checkpoint archive retained in the current conversation: 18,000 initial direct integer checks, 16,938 safe symbolic branch checks, 11,873 demoted coordinates, 1,541 merging rows, 1,000 synthetic affine-cycle cross-check instances. Twelve four-run starting skeletons: 21,600 expanded symbolic states, 36,516 feasible edges, 14,928 queued states omitted by cap; no return. Seven 600-clock P53 branches: 4,200 integer checks; only negative-drift returns in all-free branch. Exact jump: 2,712 direct integer comparisons over 50 length tuples. 15 first-contact strata with other stocks free and 108 simultaneous-contact assignments with three stocks free: 20,880 symbolic clocks, 2,028 sampled integer checks; no return at 240/160 clocks, not an all-time exclusion. Further contacts of free stocks not exhausted. Lean and Lake commands unavailable. No physical infinite-safety certificate. The independent JavaScript reproducer below was executed in this publication run: {"guards":[4,8,4,8,4,5],"delta":[6,-6,6,-6,6,-3],"calendar":[0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1],"integerChecks":576}.

Next: exact event-driven branching at the next impending demotion in the 15 strata, not extending bounded scans.

## Independent reproducible macro check (JavaScript, e.g. Node)

```js
function verify(){
  const A=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2], B=A.slice().reverse().map(x=>18-x), C=A.map(x=>18-x), D=A.slice().reverse();
  const walls=[A,B,C,D,A,B], stocks=[9,18,9,0,9,18];
  const check=x=>{if(!x)throw Error("verification failed")};
  // Each record is [symbol, variable index or -1, constant offset].
  function push(R,v,i,k){if(R.length&&R[R.length-1][0]===v){const a=R[R.length-1];check(a[1]<0||i<0);if(i>=0)a[1]=i;a[2]+=k;}else R.push([v,i,k]);}
  const R0=[];for(let j=0;j<6;j++){for(const v of walls[j])push(R0,v,-1,1);push(R0,stocks[j],j,0);}
  let R=R0.map(a=>a.slice()), d=9;const guards=Array(6).fill(1),calendar=[];
  const emit=(v,c)=>[(v+c)%10,(v+Math.floor((v+c)/10))%10,Math.floor((v+c)/10)];
  for(let t=0;t<24;t++){
    let c=0;const L=[],H=[];
    for(const [v] of R){const a=emit(v,c);L.push(a);c=a[2];}
    let e=-1;if(d>=0){e=(2*d+c)%10;c=Math.floor((2*d+c)/10);}
    for(let i=R.length-1;i>=0;i--){const a=emit(R[i][0],c);H[i]=a;c=a[2];}
    const g=c, raw=R.map(a=>a[0]).concat(d<0?[]:[2*d]);calendar.push(g);
    check(g?R[0][0]!==11||raw.some(v=>v!==0&&v!==11):raw.some(v=>v>=10));
    let p=g;const O=[];
    for(let j=0;j<R.length;j++){
      const [v,i,b]=R[j],[lf,lb]=L[j],[hl,hb]=H[j];
      const cap=g?2:3, k=i>=0?cap:Math.min(b,cap);
      if(i>=0)guards[i]=Math.max(guards[i],cap-b);
      if(g){push(O,lf+p,-1,1);if(k===2)push(O,lb+hb,i,b-1);}
      else if(k===1)push(O,lf+hl,-1,1);
      else{push(O,lf+hb,-1,1);if(k===3)push(O,lb+hb,i,b-2);push(O,lb+hl,-1,1);}
      p=hl;
    }
    if(g){if(d<0)e=p;else{push(O,e+p,-1,1);e=-1;}}
    R=O;d=e;
  }
  check(d===9&&R.length===R0.length);const delta=[];
  for(let j=0;j<R.length;j++){check(R[j][0]===R0[j][0]&&R[j][1]===R0[j][1]);if(R[j][1]<0)check(R[j][2]===R0[j][2]);else delta[R[j][1]]=R[j][2]-R0[j][2];}
  check(JSON.stringify(guards)==="[4,8,4,8,4,5]");check(JSON.stringify(delta)==="[6,-6,6,-6,6,-3]");
  check(calendar.join("")==="0001".repeat(6));
  function qrow(x,rr){return rr.flatMap(([v,i,b])=>Array((i<0?0:x[i])+b).fill(v));}
  function real(q,mid){return BigInt(q.map(v=>Math.min(9,v)).join("")+String(mid)+q.map(v=>v-Math.min(9,v)).reverse().join(""));}
  function rev(n){return BigInt(String(n).split("").reverse().join(""));} 
  let integerChecks=0;
  for(let k=0;k<24;k++){const x=guards.map((v,i)=>v+(k*(i+3)+i)%19);let z=real(qrow(x,R0),9);for(let t=0;t<24;t++){z+=rev(z);check(z!==rev(z));integerChecks++;}const a=String(z).split("").map(Number),m=Math.floor(a.length/2);check(a.length%2===1&&a[m]===9);const q=a.slice(0,m).map((v,i)=>v+a[a.length-1-i]);check(JSON.stringify(q)===JSON.stringify(qrow(x,R)));}
  return {guards,delta,calendar,integerChecks};
}
console.log(verify());
```
