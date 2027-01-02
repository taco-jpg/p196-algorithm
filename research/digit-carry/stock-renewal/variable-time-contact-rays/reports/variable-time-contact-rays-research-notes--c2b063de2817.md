# Variable-time parametric contact acceleration (2027-01-01)

**Unresolved; paper proof and computations only.** Intake main c9a7600dcc89c25c25b805107e79bcea8323730d; read the requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d, original Foundations/LychrelDigitSums.lean definitions, pinned lean/lean-toolchain and previous guarded-run-first-contact checkpoint. Main README explicitly denies an accepted existence witness. No original definition changes.

## Exact variable-duration renewal criterion

Assume a verified safe physical macro returns the same folded run skeleton and actual center, with independent stock lengths x -> x+D, entry guards x_i>=B_i, and positive actual growth. For a ray x_i(k)=a_i*k+b_i, k>=0, a_i>=0 and b_i>=B_i, the maximal number of complete safe repetitions before leaving this exact branch is

    h(k)=1+min_{D_i<0} floor((a_i*k+b_i-B_i)/(-D_i)).

Proof: the j-th entry has lengths x(k)+jD. Each decreasing guard permits precisely j<=floor((x_i-B_i)/(-D_i)); increasing guards cannot obstruct. Every completed repetition inherits actual carry, true center and safety from the physical macro. The first failed guard is not necessarily an unsafe decimal step.

Let M=lcm_{D_i<0}((-D_i)/gcd(a_i,-D_i)). For k=M*z+r every term of the minimum is an integer-affine function of z. Choose the lowest index among minimizers. Its domain is an intersection of integer half-lines (strict against earlier indices, weak against later), hence an integer interval, empty, bounded or a ray. These domains partition all k>=0. On each the exact endpoint x(k)+h(k)D is affine, with a variable number of ordinary clocks.

An exact chain of such accelerated steps and physical guarded steps that returns to the same canonical folded ray at integer-affine parameter f(k)=A*k+C, preserving a tail k>=K, and is safe at every intervening ordinary clock and positive duration, certifies all-time decimal existence by induction. For A>=1, choose K above every guard and with (A-1)K+C>=0. Take the first ordinary successor of a canonical realization if necessary to exclude time-zero palindromes. Folded coefficients plus actual center determine the next ordinary sum independently of the chosen canonical realization. This permits expanding parameter returns and varying durations, not only fixed-length additive cycles. No such return found.

## Physical P53 application

Recomputed the six-independent-stock 24-clock FFFG repeated six times branch from P53PureDoubleSplit.lean blob 4e72bb7576c9309509328a6259682b77e25ebdc3 (via previous checkpoint). Exact input B=(4,8,4,8,4,5), D=(6,-6,6,-6,6,-3), stock symbols (9,18,9,0,9,18), actual center 9, six overflows. Verified all literal run outputs and individual variable identities using the exact physical run transducer, carry idempotence and actual center. The prior checkpoint provides the full independent symbolic macro reproducer.

Example: x(k)=(8,8,5,8,5,7)+k*(1,6,1,6,1,3). Then 24(k+1) safe ordinary clocks produce exactly (14,2,11,2,11,4)+k*(7,0,7,0,7,0). The three shrinking stocks simultaneously reach bounded contact while growing stocks receive arbitrarily large reserves. This is an exact variable-time transfer, not a perpetual renewal.

## Executed checks and limitations

Python archive in the conversation contains full parametric.py, previous guarded_run.py and p53_contact.py dependencies, results.json, run.log, report and hashes. Python exited 0: 50,000 exact partition comparisons on 1,000 generated rays, 7,393 interval pieces, 2,424 ordinary decimal integer steps verifying 40 physical jumps (with final folded state and actual center), 150 integer cross-checks in 1,800 exact symbolic continuation clocks. Five selected slope ratios gave five unbounded contact pieces; one bounded piece not followed. Each tail branch raises the parameter threshold exactly as required by physical run guards; finite excluded values remain unexamined. At 360 clocks thresholds are 11,15,14,72,15; no repeated literal coefficient skeleton in these paths, no ray return. No all-width exclusion or all-time safety conclusion. Lean and Lake commands failed with exit 127; not kernel checked.

Independent JavaScript reproducer below was executed in this publication: {"partitionChecks":30000,"pieces":2253,"physicalSteps":1104}. It verifies residue interval partitions against direct formula, checks actual decimal integer steps and final folded rows/center for independent sample jumps. It is not a substitute for the full symbolic macro proof.

Next: synthesize a second physically compatible contact macro transferring reserve into one of the shrinking-stock slots; close an affine ray cycle with true carries, center, and all intervening ordinary safety. Do not simply raise the tail clock cap.

```js
function verify(){
  const B=[4,8,4,8,4,5],D=[6,-6,6,-6,6,-3],base=[8,8,5,8,5,7];
  const check=x=>{if(!x)throw Error("check failed")};
  const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
  const ids=[1,3,5], fl=Math.floor,ce=Math.ceil;
  function partition(a,b){
    const M=ids.reduce((m,i)=>lcm(m,-D[i]/gcd(a[i],-D[i])),1),out=[];
    for(let r=0;r<M;r++){
      const fs=ids.map(i=>[a[i]*M/(-D[i]),1+fl((a[i]*r+b[i]-B[i])/(-D[i]))]);
      for(let j=0;j<fs.length;j++){
        const [H,J]=fs[j];let lo=0,hi=Infinity;
        for(let i=0;i<fs.length;i++)if(i!==j){
          const [P,Q]=fs[i],A=H-P,C=Q-J-Number(i<j);
          if(A>0)hi=Math.min(hi,fl(C/A));else if(A<0)lo=Math.max(lo,ce(C/A));else if(C<0)hi=-1;
        }
        if(lo<=hi)out.push([M,r,lo,hi,H,J]);
      }
    }return out;
  }
  const A=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2], C=A.map(v=>18-v), Z=A.slice().reverse(), E=Z.map(v=>18-v), walls=[A,E,C,Z,A,E], stocks=[9,18,9,0,9,18];
  const row=x=>walls.flatMap((w,i)=>w.concat(Array(x[i]).fill(stocks[i])));
  const real=q=>BigInt(q.map(v=>Math.min(v,9)).join("")+"9"+q.map(v=>v-Math.min(v,9)).reverse().join(""));
  const rev=n=>BigInt(String(n).split("").reverse().join(""));
  const fold=n=>{const a=String(n).split("").map(Number),m=Math.floor(a.length/2);check(a.length%2===1&&a[m]===9);return a.slice(0,m).map((v,i)=>v+a[a.length-1-i]);};
  let seed=170101,random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  let partitionChecks=0,physicalSteps=0,pieces=0;
  for(let t=0;t<300;t++){
    const a=D.map(()=>random(13)),b=B.map(v=>v+random(60)),P=partition(a,b);pieces+=P.length;
    for(let k=0;k<100;k++){
      const h=1+Math.min(...ids.map(i=>fl((a[i]*k+b[i]-B[i])/(-D[i]))));
      const F=P.filter(([M,r,l,u])=>k%M===r&&fl(k/M)>=l&&fl(k/M)<=u);
      check(F.length===1);const [M,r,l,u,H,J]=F[0];check(H*fl(k/M)+J===h);partitionChecks++;
    }
  }
  for(let t=0;t<20;t++){
    const a=D.map(()=>random(7)),b=base.map(v=>v+random(7)),k=random(9),x=a.map((v,i)=>v*k+b[i]);
    const h=1+Math.min(...ids.map(i=>fl((x[i]-B[i])/(-D[i]))));
    let n=real(row(x));for(let j=0;j<24*h;j++){n+=rev(n);check(n!==rev(n));physicalSteps++;}
    check(JSON.stringify(fold(n))===JSON.stringify(row(x.map((v,i)=>v+h*D[i]))));
  }
  const P=partition([1,6,1,6,1,3],base);check(P.length===1&&P[0][4]===1&&P[0][5]===1);
  return {partitionChecks,pieces,physicalSteps};
}
console.log(verify());
```
