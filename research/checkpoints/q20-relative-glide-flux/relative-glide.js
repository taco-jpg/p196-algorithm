/*
P196 Q20 -> RobustChiralCenter, relative glide, 2026-12-31 Pacific.
COMPUTED exact integer arithmetic + conditional paper reduction only.
No finite positive Lychrel seed, no Lean proof, no ALERT.
Original exterior: calculation/decimal_frontier/lattice_formats/p8_scc.txt
at 13eab52ba0f7bc71756fffc501ed14f7700f5551, blob dd81a09902e0165a1f54683770e7e3c20824167c.
First SCC: 39-column cap, 20-column tile, GFGF. Center source:
research/checkpoints/robust-chiral-body-and-center/RobustChiralCenter.lean
blob 48c6ed6d6373f0ffb092cab885c2b47a51813353.
Exact local rule: l_i=(q_i+a_i)%10; h_i=(q_i+b_(i+1))%10;
a_(i+1)=floor((q_i+a_i)/10), b_i=floor((q_i+b_(i+1))/10).
Output l_i+h_(i-g), g=0 or 1; real head G output 1+l_0.
The outer ring has 4-clock glide +10, inner ring 4-clock glide +1.
Relative return T=4m, D=10m mod20, D=m mod3, 0<=D<=m.
Shortest positive candidate T52 D10, inner growth3, not T80.
Six relative returns restore absolute T8 and T12 phases: T312 D60,
total growth78, inner growth18. Conditional assembly: choose enough exterior
and center tiles to contain the finite defect trajectory at every phase;
match both exact periodic ports and true center. The physical cap has outer
pair sums 17 at growth input, 8 at flat input. Growth output first/last
digits 1/7; flat output outer pair 17 is odd. Thus nonpalindrome safety
follows from exact head and clock consistency, once closure is constructed.
No assumption that the relative return exists.
For two configurations with identical infinite periodic tails, finite
charge difference in raw coefficients doubles modulo 9: carry corrections
telescope; the growth delay only reindexes high digits. For a step splice
reference R_t at cut x, let phi_t(x)=sum(A(R_t)-R_(t+1)); both differences
finite. When cut moves d on growth, defect charge evolves
delta'=2delta+phi_t(x)-sum_{i=x}^{x+d-1}(O_(t+1)(i)-C_(t+1)(i)) mod9.
For T52 all 120 phase/cut choices pass modulo9 but force one residue mod3.
A concrete nonuniform 10-advance schedule has cyclic charge trace; it is
only a necessary flux schedule, NOT a physical recurrence. The schedule
was obtained by minimizing the sum of centered mod9 charges by finite DP.
Independent local Python/QF_BV solver for that particular schedule: envelope
W4 solver-reported UNSAT, W8,12,16,20,24,32 UNKNOWN (1.6s limit).
No UNSAT proof object; no inference to other envelopes/schedules.
Run node relative-glide.js for exact checks and sharp-seam forward tests.
Run node relative-glide.js --smt 4 > t52.smt2; z3 t52.smt2
for the selected envelope model (no built-in timeout).
Serotine AGENT_LIMIT prevented registration; Lean toolchain absent locally.
*/
function research(mode="check",width=4){
 const assert=(b,m="assertion")=>{if(!b)throw Error(m)};
 const mod=(x,n)=>((x%n)+n)%n, at=(w,i)=>w[mod(i,w.length)], eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]), sum=a=>a.reduce((x,y)=>x+y,0);
 const B=[17,5,0,1,13,4,14,12,9,8,15,16,17,13,17,9,1,4,4,11,8,16,0,9,14,11,9,11,6,13,18,9,4,7,17,15,9,7,13];
 const Q=[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13];
 function ap(w,i){for(let j=1;j<=w.length;j++){let q=at(w,i-j);if(q!==9)return +(q>9)}throw Error("no reset")}
 function bp(w,i){for(let j=0;j<w.length;j++){let q=at(w,i+j);if(q!==9)return +(q>9)}throw Error("no reset")}
 function norm(q,a,b){let l=[],h=Array(q.length);for(let z of q){let s=z+a;l.push(s%10);a=Math.floor(s/10)}for(let i=q.length-1;i>=0;i--){let s=q[i]+b;h[i]=s%10;b=Math.floor(s/10)}return [l,h,a,b]}
 function ring(q,g){let a=ap(q,0),b=bp(q,0),[l,h,a1,b1]=norm(q,a,b);assert(a===a1&&b===b1);return l.map((z,i)=>z+at(h,i-g))}
 function phases(w,n){let r=[w];for(let t=0;t<n;t++)r.push(ring(r[t],1-t%2));assert(eq(r[0],r.pop()));return r}
 let O=phases(Q,8),C=[phases([9,0,18],12),phases([18,0,9],12)];
 let cap=B,caps=[];for(let t=0;t<8;t++){let g=1-t%2;caps.push(cap);let [l,h,a,b]=norm([...cap,...O[t],...O[t]],0,bp(O[t],0));assert(b===g);let z=l.map((v,i)=>v+(g&&i===0?1:h[i-g]));assert(eq(z.slice(39,59),O[(t+1)%8]));cap=z.slice(0,39)}assert(eq(cap,B));assert(caps.every((r,t)=>r[0]===(t%2?8:17)));
 function o(t,x){return at(O[mod(t,8)],x)}
 function c(t,x,k,s){return at(C[k][mod(t,12)],x+s)}
 function compatible(T,D,k=0,s=0){return Q.every((v,i)=>v===o(T,i+D))&&C[k][0].every((v,i)=>c(0,i,k,s)===c(T,i+D,k,s))}
 for(let t=0;t<24;t++){assert(Q.every((_,i)=>o(t+4,i+10)===o(t,i)));for(let k=0;k<2;k++)assert(C[k][0].every((_,i)=>c(t+4,i+1,k,0)===c(t,i,k,0)))}
 const candidates=[];for(let T=2;T<=160;T+=2)for(let D=1;D<=Math.floor(T/4);D++)if(compatible(T,D))candidates.push([T,D,Math.floor(T/4)-D]);assert(eq(candidates[0],[52,10,3]));
 // The finite word is inserted at x between exact infinite tails. Compare after
 // normalizing enough complete non-nine reset periods on both sides.
 function raw(t,x,w,k,s){let lo=x-42,hi=x+w.length+42,arr=[];for(let i=lo;i<hi;i++)arr.push(i<x?o(t,i):i<x+w.length?w[i-x]:c(t,i,k,s));let [l,h]=norm(arr,ap(O[t%8],lo),bp(C[k][t%12],hi+s)),g=1-t%2;let z=l.slice(1).map((v,i)=>v+h[i+1-g]);lo++;assert(z.slice(0,20).every((v,i)=>v===o(t+1,lo+i)));assert(z.slice(-6).every((v,i)=>v===c(t+1,lo+z.length-6+i,k,s)));return [lo,z]}
 function advance(t,x,w,k,s){let [lo,z]=raw(t,x,w,k,s),a=0,b=z.length;while(a<b&&z[a]===o(t+1,lo+a))a++;assert(a<b);while(b>a&&z[b-1]===c(t+1,lo+b-1,k,s))b--;return [lo+a,z.slice(a,b)]}
 let cache=new Map();
 function flux(t,x,k,s){t=mod(t,24);x=mod(x,60);let key=[t,x,k,s].join(",");if(cache.has(key))return cache.get(key);let [lo,z]=raw(t,x,[],k,s),v=sum(z.map((q,i)=>q-(lo+i<x?o(t+1,lo+i):c(t+1,lo+i,k,s))));cache.set(key,v);return v}
 function gate(T,D,x,k,s){assert(compatible(T,D,k,s));let a=0;for(let t=0;t<T;t++)a=mod(2*a+flux(t,x,k,s),9);let b=0;for(let j=0;j<D;j++)b+=o(T,x+j)-c(T,x+j,k,s);let p=1;for(let t=0;t<T;t++)p=2*p%9;return Array.from({length:9},(_,i)=>i).filter(i=>mod((p-1)*i-b+a,9)===0)}
 let histogram={};for(let k=0;k<2;k++)for(let x=0;x<20;x++)for(let s=0;s<3;s++){let r=gate(52,10,x,k,s).join(",");histogram[r]=(histogram[r]||0)+1}assert(histogram["0,3,6"]===30&&histogram["1,4,7"]===51&&histogram["2,5,8"]===39);
 const A=new Set([0,18,20,22,24,26,44,46,48,50]);
 let q=0,x=0,trace=[0];for(let t=0;t<52;t++){let d=+A.has(t);assert(!d||t%2===0);q=mod(2*q+flux(t,x,0,2)-d*(o(t+1,x)-c(t+1,x,0,2)),9);x+=d;trace.push(mod(q+4,9)-4)}assert(q===0&&x===10&&sum(trace.map(Math.abs))===64);
 if(mode==="smt"){
  // Exact finite computational envelope for this one nonuniform schedule.
  // It does NOT prescribe the minimal defect width, but cannot prove other
  // schedules or profiles impossible. Output SMT-LIB2; run with z3.
  let W=width,ss=["(set-logic QF_BV)"],X=[0];assert(W>=1);for(let t=0;t<52;t++)X.push(X[t]+ +A.has(t));
  let bv=x=>`(_ bv${x} 5)`,add=(x,y)=>`(bvadd ${x} ${y})`,sub=(x,y)=>`(bvsub ${x} ${y})`,carry=x=>`(ite (bvuge ${x} ${bv(10)}) ${bv(1)} ${bv(0)})`,digit=x=>`(ite (bvuge ${x} ${bv(10)}) ${sub(x,bv(10))} ${x})`;
  let decl=v=>(ss.push(`(declare-const ${v} (_ BitVec 5))`),v),en=(u,v)=>ss.push(`(assert (= ${u} ${v}))`),def=(v,e)=>(ss.push(`(define-fun ${v} () (_ BitVec 5) ${e})`),v);
  let Z=Array.from({length:52},(_,t)=>Array.from({length:W},(_,i)=>decl(`q_${t}_${i}`)));for(let row of Z)for(let v of row)ss.push(`(assert (bvule ${v} ${bv(18)}))`);
  for(let t=0;t<52;t++){let g=1-t%2,d=+A.has(t),x=X[t],or=O[t%8],ir=C[0][t%12],z=Z[t],z1=Z[(t+1)%52],a=[bv(ap(or,x))],b=[bv(bp(or,x))];for(let i=1;i<W;i++){a.push(decl(`a_${t}_${i}`));b.push(decl(`b_${t}_${i}`))}a.push(bv(ap(ir,x+W+2)));b.push(bv(bp(ir,x+W+2)));let l=[],h=[];
   for(let i=0;i<W;i++){let p=add(z[i],a[i]),r=add(z[i],b[i+1]);en(a[i+1],carry(p));en(b[i],carry(r));l.push(def(`l_${t}_${i}`,digit(p)));h.push(def(`h_${t}_${i}`,digit(r)))}
   let prev=bv((o(t,x-1)+bp(or,x))%10);
   for(let i=0;i<W+g;i++){let li=i===W?bv((c(t,x+W,0,2)+ap(ir,x+W+2))%10):l[i],hi=g?(i===0?prev:h[i-1]):h[i],j=i-d;en(add(li,hi),j>=0&&j<W?z1[j]:bv(j<0?o(t+1,x+i):c(t+1,x+i,0,2)))}
  }
  return ss.join("\n")+"\n(check-sat)\n";
 }
 // Exhaustive sharp interfaces (no arbitrary finite defect inserted).
 let min52=Infinity,min80=Infinity,hits52=0,hits80=0;
 for(let k=0;k<2;k++)for(let x=0;x<20;x++)for(let s=0;s<3;s++){let xx=x,w=[];for(let t=0;t<80;t++){[xx,w]=advance(t,xx,w,k,s);if(t===51){min52=Math.min(min52,w.length);if(xx===x+10&&!w.length)hits52++}if(t===79){min80=Math.min(min80,w.length);if(xx===x+20&&!w.length)hits80++}}}
 assert(hits52===0&&hits80===0);
 return {candidates,histogram,advances:[...A],trace,min52,min80,hits52,hits80,rootHead:caps.map(r=>r[0])};
}
if(process.argv[2]==="--smt")process.stdout.write(research("smt",Number(process.argv[3]||4)));else console.log(JSON.stringify(research(),null,2));
