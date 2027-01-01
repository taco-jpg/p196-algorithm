#!/usr/bin/env node
/*
Variable-cap ancestry barrier and six-clock small-nine birth extension.
2027-01-01; exact finite transducer certificate plus analytic all-parameter proof.
Inputs (Git blobs, not commits):
  e8b3e44236dc8700c73c28201f63b2adbfcedcda (24-clock collars JSON)
  993b792437aa18620b572ff72704500eefa8f6a5 (5-clock birth JSON)
Usage: node variable-cap-ancestry-barrier.js collars.json birth.json

Let q be the ordered mirrored digit sums, c the doubled middle digit (or null).
A true F/G cell is exactly the transition enumerated below: p=20l+10h+d,
q=x, H is the next high carry, r=20 floor((x+l)/10)+10H+(G?(x+H)%10:0),
h=floor((x+H)/10), and output is (x+l)%10+(G?d:(x+H)%10).
Every real carry path is included. The internal G factor rejection therefore
needs no exterior port assumptions. All enumerations use exact small integers.

RESULT A: for each of 12 repaired collars z=3,4,5, enumerate ALL local 24-step
preimages of its final 10-cell word with the published fixed full-port
interfaces. There are 3,6,3 at each rank. All 48 alternatives contain a
G-forbidden factor in the collar plus the four unchanged cells immediately
before it. Arbitrary independent edits at other stock cuts do not change this
factor. The head q0=1 excludes F: a flat step from a positive root enters
at (l,h)=(0,0), so q0' = 2q0+H >= 2. Hence every such repaired source is
a folded Garden-of-Eden word, including all cap substitutions under the
same interfaces. This applies to any nonempty subset of these repairs.

Stronger numerical statement: fixed input width d and integer y=R(n)
determine all folded sums uniquely. Strip outer coefficients recursively:
y=q0(10^(d-1)+1)+10*y_inner, with 0<=10*y_inner<=20(10^(d-2)-1).
The candidates for q0 congruent to y mod 10 differ by at least 10, so
their residual intervals are disjoint. Finish with one even center
coefficient or empty center. The N source head 1,5,11 forces R(n) to
start 16 and end 1, at unchanged width. A shorter-width alias would
require a growth step with input q0=11 (q0 mod10=1), hence output
starts 11 or 12, impossible. Wider aliases are impossible since R(n)>=n.
Thus for a repaired source n there is NO m with R^k(m)=R(n), k>=2:
its penultimate fold would have to equal the Garden-of-Eden fold.
This does not exclude mergers at later iterates.

RESULT B: every one of the 12 published GFFFG z=0,1,2 birth paths has an
additional F predecessor of doubled center 14, head 5,2,3,3,3,16,4,8,
with the same seven independent q9 loop cuts. The new exact calendar
is FGFFFG. True head, center, every carry column and odd-pair safety
are checked. At each cut all six full ports self-loop; inserting any
number of identical columns preserves every transition, independent
of all other cuts, with no extrapolation from sampled widths.
For the endpoint target S and the new earlier root T, for arbitrary
actual realizations and all seven nonnegative pumps,
  R^7(T)=R(S), width(T)=width(S)-2,
  FirstHit(S,h) implies FirstHit(T,h+6).
This improves the old gain by one without increasing width.

RESULT C: the new birth cap is still terminal for DIRECT ancestry.
The product inverse accepts all columnwise preimages of a fixed
calendar (states are vectors of full ports, transitions read columns
from head toward center). At every pump cut take positive transitive
closure of the q9 transition; this recognizes the UNION of ALL pump
exponents, not just loop-preserving inverse paths. The languages
FF,G,GF,GFF,GFFF are all rejected before terminal for all 12 types.
Any direct earlier history with >=2 clocks either has suffix FF, or
has a last G followed by 0..3 F. Four consecutive F ending at head
q0=10 are impossible, since F doubles q0 or more from a positive
head. These are derived exhaustive cases, not arbitrary time limits.
In particular, no two-step folded ancestor exists for the birth
source, regardless of which F predecessor is selected. The extra F
ancestor has no direct ancestor. Moreover R(birth source) ends 0,
so any positive input must have head sum10 and grow; fixed width
uniqueness eliminates cross-width numerical aliases there as well.
R(extra F ancestor) starts 5, so a shorter growth alias cannot exist.
Later coalescence with different intermediate folds remains open.

Scope: exact analytic/executable result, no Lean kernel replay, no
existence claim, no closed recursive selector. The finite-root
obstruction is to direct ancestry; any further width-decreasing
selector must merge at a later future, or change the physical
interfaces, not simply choose a different fixed-interface collar.
*/

const fs=require('fs');
const P=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const Q=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
console.log(JSON.stringify((function verify(P,Q) {
  "use strict";
  const A=(x,m)=>{if(!x)throw Error(m)},key=x=>x.join(","),eq=(a,b)=>a.c===b.c&&key(a.q)===key(b.q),table={};
  const ports=g=>g?Array.from({length:40},(_,i)=>i):[0,10,20,30];
  for(const g of [0,1])for(const s of ports(g))for(let a=0;a<=18;a++){
    let out=[],l=Math.floor(s/20),h=Math.floor(s/10)%2,d=s%10;
    for(let H=0;H<=1;H++)for(let x=0;x<=18;x++){
      if(Math.floor((x+H)/10)!==h)continue;
      let y=(x+H)%10,r=20*Math.floor((x+l)/10)+10*H+(g?y:0);
      if((x+l)%10+(g?d:y)===a)out.push([x,r]);
    }
    table[[g,s,a]]=out;
  }
  function localInverse(y,g,L,R) {
    let out=[];
    function go(i,s,q){if(i===y.length){if(s===R)out.push(q.slice());return}
      for(const [x,r] of table[[g,s,y[i]]]){q.push(x);go(i+1,r,q);q.pop()}
    }
    go(0,L,[]);return out;
  }
  function localReach(y,g){
    let ss=new Set(ports(g));
    for(const a of y){let next=new Set;for(const s of ss)for(const [,r] of table[[g,s,a]])next.add(r);ss=next;}
    return ss.size;
  }
  function shortestBad(y){for(let n=1;n<=y.length;n++)for(let i=0;i+n<=y.length;i++){let f=y.slice(i,i+n);if(!localReach(f,1))return f;}return null;}
  let collars=[];
  A(P.rows[0].q[0]===1&&P.rows[0].q[1]===5&&P.rows[0].q[2]===11,"N head");
  for(const p of P.patches){
    let a=[p.path[24].q];
    for(let t=23;t>=0;t--){
      let r=p.path[t];
      a=[...new Map(a.flatMap(y=>localInverse(y,P.rows[t].g,r.p[0],r.p.at(-1))).map(y=>[key(y),y])).values()];
    }
    A(a.length===(p.z===4?6:3)&&a.some(x=>key(x)===key(p.path[0].q)),"exhaustive collar count");
    A(p.L>=4&&P.I0.every(([l,h])=>h<p.L-4||l>=p.L),"left context untouched by rank edits");
    const roots=a.map(y=>{
      let context=P.rows[0].q.slice(p.L-4,p.L).concat(y);
      let bad=shortestBad(context);
      A(bad!==null,"G forbidden factor");
      return {q:y,bad};
    });
    collars.push({rank:p.k,z:p.z,roots});
  }
  // Fixed-height product inverse, accepting the ENTIRE pumped target language.
  // At a marked target column, positive transitive closure means 1+x copies,
  // for ANY x>=0, independently of all other markers. Not a width search.
  function languageInverse(target,gs,cuts) {
    const h=gs.length,cs=new Set(cuts),head=gs.map(g=>g?11:0);
    let states=new Map([[key(head),head]]),counts=[],memo=new Map;
    function trans(v,a,first){
      let k=[key(v),a,first].join("|");if(memo.has(k))return memo.get(k);
      let out=new Map,rs=[];
      function go(t,x){if(t<0){out.set(key(rs),rs.slice());return}
        for(const [q,r] of table[[gs[t],v[t],x]]){if(first&&!q)continue;rs[t]=r;go(t-1,q);}
      }
      go(h-1,a);memo.set(k,out);return out;
    }
    for(let i=0;i<target.q.length;i++){
      let next=new Map;
      for(const v of states.values())for(const [k,r] of trans(v,target.q[i],i===0))next.set(k,r);
      if(cs.has(i)){
        let queue=[...next.values()];
        for(let j=0;j<queue.length;j++)for(const [k,r] of trans(queue[j],target.q[i],false))
          if(!next.has(k)){next.set(k,r);queue.push(r)}
      }
      states=next;counts.push(states.size);
      if(!states.size)return {fail:i,max:Math.max(...counts)};
    }
    return {remaining:states.size,max:Math.max(...counts)};
  }
  function flatWitness(target,cuts){
    let states=new Map([[0,{q:[],p:[]}]]),cs=new Set(cuts);
    for(let i=0;i<target.q.length;i++){
      let next=new Map;
      for(const [s,v] of states)for(const [x,r] of table[[0,s,target.q[i]]]){
        if((i===0&&!x)||(cs.has(i)&&s!==r))continue;
        if(!next.has(r))next.set(r,{q:v.q.concat(x),p:v.p.concat(s)});
      }
      states=next;
    }
    for(const [s,v] of states)for(let c=0;c<=18;c+=2){
      let l=Math.floor(s/20),h=Math.floor(s/10)%2;
      if(Math.floor((c+l)/10)===h&&2*((c+l)%10)===target.c)
        return {q:v.q,p:v.p.concat(s),c,g:0};
    }
    return null;
  }
  function verifyStep(a,b){
    A(a.q.length+1===a.p.length&&a.p[0]===11*a.g&&a.q[0]>0,"head");
    A(a.q.some(x=>x%2),"odd pair safety");
    for(let i=0;i<a.q.length;i++)A(table[[a.g,a.p[i],b.q[i]]].some(([q,r])=>q===a.q[i]&&r===a.p[i+1]),"column");
    let s=a.p.at(-1),l=Math.floor(s/20),h=Math.floor(s/10)%2,d=s%10;
    if(a.c===null)A(l===h&&b.q.length===a.q.length&&b.c===(a.g?2*d:null),"even terminal");
    else{
      A(a.c>=0&&a.c<=18&&a.c%2===0&&Math.floor((a.c+l)/10)===h,"odd terminal");
      let z=(a.c+l)%10;
      if(a.g)A(b.q.length===a.q.length+1&&b.q.at(-1)===z+d&&b.c===null,"odd G terminal");
      else A(b.q.length===a.q.length&&b.c===2*z,"odd F terminal");
    }
  }
  function seed(r){let hi=r.q.map(x=>Math.min(x,9));return BigInt(hi.join("")+(r.c===null?"":String(r.c/2))+r.q.map((x,i)=>x-hi[i]).reverse().join(""))}
  function fold(n){let a=[...String(n)].map(Number),m=Math.floor(a.length/2);return {q:a.slice(0,m).map((x,i)=>x+a[a.length-1-i]),c:a.length%2?2*a[m]:null}}
  function step(n){return n+BigInt([...String(n)].reverse().join(""))}
  function pump(r,cuts,xs){return {q:r.q.flatMap((x,i)=>Array(1+(xs[cuts.indexOf(i)]??0)).fill(x)),c:r.c}}
  let birth=[],checks=0,columns=0;
  for(const X of Q.cases){
    const target=X.rows[0];
    A(target.c===8&&target.q[0]===10&&X.cuts.every(i=>i>0&&target.q[i]===9),"birth target");
    let f=flatWitness(target,X.cuts);A(f&&f.q[0]===5&&f.c===14&&X.cuts.every(i=>f.q[i]===9),"new flat precursor");
    let rows=[f,...X.rows];
    A(key(rows.slice(0,-1).map(r=>r.g))==="0,1,0,0,0,1","six clock calendar");
    for(let t=0;t<6;t++){
      verifyStep(rows[t],rows[t+1]);columns+=rows[t].q.length;
      for(const i of X.cuts)A(rows[t].p[i]===rows[t].p[i+1],"independent loop");
    }
    A(rows.at(-1).q.some(x=>x%2),"endpoint safety");
    // Every direct history of length >=2 has suffix FF, G, GF, GFF or GFFF,
    // or >=4 consecutive F, the latter impossible because q0 doubles at F.
    let rejects={};
    for(const gs of [[0,0],[1],[1,0],[1,0,0],[1,0,0,0]]){
      let r=languageInverse(target,gs,X.cuts);
      A(r.fail!==undefined,"entire pumped language rejected");
      rejects[key(gs)]=r;
    }
    for(const xs of [Array(7).fill(0),[1,2,3,4,5,6,7]]){
      let rr=rows.map(r=>pump(r,X.cuts,xs)),n=seed(rr[0]),m=seed(rr.at(-1)),w=n.toString().length;
      for(let t=0;t<rr.length;t++){A(eq(fold(n),rr[t]),"actual folded state");A(String(n)!==[...String(n)].reverse().join(""),"actual safety");n=step(n);checks++}
      A(n===step(m)&&m.toString().length-w===2,"exact numeric splice and strict width reduction");
    }
    birth.push({rank:X.k,z:X.z0,head:f.q.slice(0,8),center:f.c,cutPorts:X.cuts.map(i=>f.p[i]),rejects});
  }
  A(collars.length===12&&birth.length===12,"all boundary types");
  return {collars,birth,checks,columns};
})(P,Q),null,2));
