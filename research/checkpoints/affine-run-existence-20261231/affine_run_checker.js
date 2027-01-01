// Exact affine folded-run recurrence checker; exploratory, not Lean-verified.
// Run: node affine_run_checker.js
// Parameter x ranges independently over N^d. A,b are bigint arrays.
// A successful verify(base,T,A,b) would prove existence by choosing step(realize(base,0))
// and iterating x -> A*x+b. No decimal positive certificate is supplied here.
function affineEngine(){
  // All lengths are bigint affine forms [constant, coefficient_1, ...].
  const fail=s=>{throw Error(s)}, req=(p,s)=>{if(!p)fail(s)};
  const add=(a,b)=>a.map((v,i)=>v+b[i]), sub=(a,b)=>a.map((v,i)=>v-b[i]);
  const zero=a=>a.every(v=>v===0n);
  const eq=(a,b)=>zero(sub(a,b));
  const nz=a=>a[0]>0n&&a.every(v=>v>=0n);
  const le=(a,b)=>sub(b,a).every(v=>v>=0n);
  const lit=(d,n)=>[BigInt(n),...Array(d).fill(0n)];
  // Only identically zero or uniformly strictly positive lengths are allowed.
  const append=(r,q,l)=>{if(zero(l))return;req(nz(l),"length not uniformly positive");if(r.length&&r.at(-1)[0]===q)r.at(-1)[1]=add(r.at(-1)[1],l);else r.push([q,l]);};
  const min=(a,b)=>le(a,b)?a:le(b,a)?b:fail("parameter-dependent cut ordering");
  function advance(row){
    const {runs,center}=row;req(runs.length>0,"empty folded row");
    const d=runs[0][1].length-1, one=lit(d,1), z=lit(d,0);
    req(center===null||(Number.isInteger(center)&&center>=0&&center<=9),"invalid center");
    req(runs[0][0]>0,"leading zero pair");
    for(const [q,l] of runs)req(Number.isInteger(q)&&q>=0&&q<=18&&l.length===d+1&&nz(l),"invalid folded run");
    let half=runs.reduce((a,[,l])=>add(a,l),z);
    const cols=[];for(const [q,l] of runs)append(cols,q,l);
    if(center!==null)append(cols,2*center,one);
    for(const [q,l] of [...runs].reverse())append(cols,q,l);
    // Addition goes from least to most significant. The sums are symmetric.
    const digits=[];let c=0;
    for(const [s,l] of cols){
      append(digits,(s+c)%10,one);c=Math.floor((s+c)/10);
      append(digits,(s+c)%10,sub(l,one)); // carry map is idempotent
    }
    const grow=c===1;if(grow)append(digits,c,one);
    req(digits.at(-1)[0]>0,"noncanonical output");
    const odd=(center!==null)!==grow;
    if(grow&&center!==null)half=add(half,one);
    let left=digits.length-1,right=0,ll=digits[left][1],rr=digits[right][1],h=half;
    const out=[];let mismatch=false;
    while(!zero(h)){
      req(nz(h),"parameter-dependent half remainder");
      const n=min(h,min(ll,rr));
      req(nz(n),"parameter-dependent overlap");
      const a=digits[left][0],b=digits[right][0];
      append(out,a+b,n);if(a!==b)mismatch=true;
      h=sub(h,n);ll=sub(ll,n);rr=sub(rr,n);
      if(zero(ll)&&!zero(h)){left--;ll=digits[left][1];}
      if(zero(rr)&&!zero(h)){right++;rr=digits[right][1];}
    }
    let nextCenter=null;
    if(odd){if(zero(ll)){left--;req(left>=0,"missing true center");ll=digits[left][1];}req(nz(ll),"ambiguous true center");nextCenter=digits[left][0];}
    return {row:{runs:out,center:nextCenter},safe:mismatch,grow,digits};
  }
  function sameRow(a,b){return a.center===b.center&&a.runs.length===b.runs.length&&a.runs.every(([q,l],i)=>q===b.runs[i][0]&&eq(l,b.runs[i][1]));}
  function subst(row,A,b){
    const d=b.length;req(A.length===d&&A.every(r=>r.length===d&&r.every(x=>x>=0n))&&b.every(x=>x>=0n),"parameter update leaves orthant");
    return {center:row.center,runs:row.runs.map(([q,l])=>{
      req(l.length===d+1,"parameter dimension mismatch");
      return [q,[l[0]+b.reduce((s,v,i)=>s+v*l[i+1],0n),...b.map((_,j)=>A.reduce((s,r,i)=>s+r[j]*l[i+1],0n))]];
    })};
  }
  function verify(base,T,A,b){
    req(Number.isSafeInteger(T)&&T>0,"invalid period");let r=base;
    for(let t=0;t<T;t++){const z=advance(r);req(z.safe,"unsafe output at phase "+(t+1));r=z.row;}
    req(sameRow(r,subst(base,A,b)),"return identity failed");
    return true;
  }
  function unfold(row,x){
    const q=[];for(const [v,l] of row.runs){const len=l[0]+x.reduce((s,t,i)=>s+t*l[i+1],0n);req(len<=100000n,"test row too large");for(let j=0n;j<len;j++)q.push(v);}
    return q;
  }
  function realize(row,x){
    const q=unfold(row,x),left=q.map(v=>Math.min(9,v)).join(""),right=q.map(v=>v-Math.min(9,v)).reverse().join("");
    return BigInt(left+(row.center===null?"":row.center)+right);
  }
  function fold(n){
    const s=String(n),q=[];let safe=false;for(let i=0;i<Math.floor(s.length/2);i++){q.push(Number(s[i])+Number(s[s.length-1-i]));safe ||= s[i]!==s[s.length-1-i];}
    return {q,center:s.length%2?Number(s[Math.floor(s.length/2)]):null,safe};
  }
  return {advance,verify,realize,unfold,fold,append,lit};
}
function testEngine(E){
 let exact=0,symbolic=0,skipped=0;
 const check=(row,x,z)=>{
   const n=E.realize(row,x),m=n+BigInt(String(n).split("").reverse().join(""));
   const f=E.fold(m);
   if(f.center!==z.row.center||f.safe!==z.safe||JSON.stringify(f.q)!==JSON.stringify(E.unfold(z.row,x)))throw Error("exact mismatch "+n);
 };
 for(let a=1;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++)for(let mid=-1;mid<10;mid++){
   const runs=[];for(const q of [a,b,c])E.append(runs,q,[1n]);
   const row={runs,center:mid<0?null:mid};check(row,[],E.advance(row));exact++;
 }
 for(let a=1;a<=18;a++)for(let b=0;b<=18;b++)for(let mid=-1;mid<10;mid++){
   const runs=[];E.append(runs,a,[3n,1n,0n]);E.append(runs,b,[3n,0n,1n]);
   const row={runs,center:mid<0?null:mid};let z;
   try{z=E.advance(row)}catch(e){skipped++;continue;}
   for(const x of [[0n,0n],[1n,2n],[5n,0n],[0n,8n]]){check(row,x,z);symbolic++;}
 }
 let reject=false;try{E.verify({runs:[[9,[3n,1n]]],center:null},1,[[1n]],[1n])}catch(e){reject=true;}
 if(!reject)throw Error("false positive negative control");
 return {exact,symbolic,skipped,negativeControlRejected:reject};
}
if(typeof require!=="undefined"&&require.main===module)console.log(testEngine(affineEngine()));
if(typeof module!=="undefined")module.exports={affineEngine,testEngine};
