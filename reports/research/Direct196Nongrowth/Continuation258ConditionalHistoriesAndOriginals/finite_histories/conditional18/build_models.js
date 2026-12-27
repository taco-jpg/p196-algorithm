function buildReport(input) {
 const key=s=>s.join(","), eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const states=Array.from({length:64},(_,n)=>Array.from({length:6},(_,i)=>(n>>(5-i))&1));
 const edges=new Map(states.map(s=>[key(s),[]]));
 for(const s of states) {
  const [lh,bh,lg,bg,lf,bf]=s;
  for(let x=0;x<19;x++)for(let bhn=0;bhn<2;bhn++)for(let bgn=0;bgn<2;bgn++)for(let bfn=0;bfn<2;bfn++) {
   if(Math.floor((x+bhn)/10)!==bh)continue;
   const y=(x+lh)%10+(x+bhn)%10;
   if(Math.floor((y+bgn)/10)!==bg)continue;
   const z=(y+lg)%10+(y+bgn)%10;
   if(Math.floor((z+bfn)/10)!==bf)continue;
   const dst=[Math.floor((x+lh)/10),bhn,Math.floor((y+lg)/10),bgn,Math.floor((z+lf)/10),bfn];
   edges.get(key(s)).push({H:x,G:y,F:z,start:s,end:dst});
  }
 }
 const START=[0,0,0,0,0,1];
 const GPROFILES=[
 [[3,4,15],[1,0,0,1],[0,0,1,0]],
 [[3,14,14],[0,0,1,1],[0,1,1,1]],
 [[13,4,5],[1,1,0,0],[1,0,0,0]],
 [[13,14,4],[0,1,1,0],[1,1,0,1]],
 [[3,9,15],[0,0,0,1],[0,1,1,0]],
 [[13,9,4],[1,1,1,0],[1,0,0,1]]
 ];
 function followPrefix(pref) {
  let paths=[[]];
  for(let i=0;i<5;i++)paths=paths.flatMap(p=>edges.get(key(p.length?p[p.length-1].end:START)).filter(e=>["H","G","F"].every(k=>e[k]===pref[k][i])).map(e=>p.concat([e])));
  return paths;
 }
 function shortest(start,goal) {
  const queue=[start],seen=new Map([[key(start),null]]);let at=0;
  while(at<queue.length) {
   let s=queue[at++];
   if(goal(s)) {
    const out=[];while(seen.get(key(s))!==null){const [prev,e]=seen.get(key(s));out.push(e);s=prev;}
    return out.reverse();
   }
   for(const e of edges.get(key(s)))if(!seen.has(key(e.end))){seen.set(key(e.end),[s,e]);queue.push(e.end);}
  }
  return null;
 }
 function matchingTarget(start,prof) {
  const [vals,lo,ba]=prof;let out=[[]];
  for(let i=0;i<3;i++)out=out.flatMap(p=>edges.get(key(p.length?p[p.length-1].end:start)).filter(e=>
   e.G===vals[i]&&e.F===[7,9,10][i]&&eq(e.start.slice(2,4),[lo[i],ba[i]])&&eq(e.end.slice(2,4),[lo[i+1],ba[i+1]])&&e.start[5]===[0,1,1][i]&&e.end[4]===[0,0,1][i]).map(e=>p.concat([e])));
  return out;
 }
 function carry(q){const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;}
 function nextRow(q){const c=carry(q),d=q.map((x,i)=>(x+c[i])%10);if(c[c.length-1])d.push(c[c.length-1]);return d.map((x,i)=>x+d[d.length-1-i]);}
 function completeWord(path,v){const half=path.map(e=>e.H),rows=[half.concat(half.slice().reverse())];for(let i=0;i<5;i++)rows.push(nextRow(rows[rows.length-1]));const [H,G,F,A,E,D]=rows;return {width:H.length,v,H,G,F,A,E,D,clocks:rows.slice(0,5).map(q=>carry(q).slice(-1)[0]),current_prefix:D.slice(0,6)};}
 function validateWord(w,v,prof){
  const L=w.width,{H,G,F,A,E,D}=w,rows=[H,G,F,A,E,D],cg=carry(G),cf=carry(F);
  const tests=[rows.every(q=>eq(q,q.slice().reverse())&&q.every(x=>x>=0&&x<=18)&&q[0]>0),carry(H).slice(-1)[0]===0,carry(G).slice(-1)[0]===0,cf.slice(-1)[0]===1,eq(F.slice(v,v+3),[7,9,10]),eq(A.slice(v+1,v+3),[17,0]),eq(G.slice(v,v+3),prof[0]),eq(cg.slice(v,v+4),prof[1]),eq([0,1,2,3].map(i=>cg[L-v-i]),prof[2]),eq(cf.slice(v+1,v+4),[0,0,1]),eq([0,1,2].map(i=>cf[L-v-i]),[0,1,1]),v+2<L];
  if(tests.some(x=>!x))throw Error("Invalid finite model");
  return {current_six_matches:eq(D.slice(0,6),[1,7,15,11,6,14]),all_five_clock_matches:eq(w.clocks,[0,0,1,1,1]),conditional_A_v_eleven:A[v]===11,seventh_F5:F[5],fixed_HGF_prefix_matches:true};
 }
 const diagonal=s=>s[0]===s[1]&&s[2]===s[3]&&s[4]===s[5];
 const lex=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const results=[];
 for(const pref of input.prefixes) {
  const p5=followPrefix(pref),p6=p5.flatMap(p=>edges.get(key(p[p.length-1].end)).filter(e=>e.F===6||e.F===15).map(e=>p.concat([e])));
  const prefixReport={prefix:pref,path_count_after5:p5.length,path_count_after6:p6.length,targets:[]};
  for(const prof of GPROFILES) {
   const found=[];
   for(const pre of p6) {
    const start=pre[pre.length-1].end,startKey=key(start)+"|"+pre[pre.length-1].F;
    const queue=[{state:start,path:[],lastF:pre[pre.length-1].F}],reach=new Map([[startKey,queue[0]]]);let at=0;
    while(at<queue.length){const item=queue[at++],s=item.state;for(const e of edges.get(key(s))){const k=key(e.end)+"|"+e.F;if(!reach.has(k)){const next={state:e.end,path:item.path.concat([e]),lastF:e.F};reach.set(k,next);queue.push(next);}}}
    for(const {state:s,path:mid} of reach.values())for(const target of matchingTarget(s,prof)) {
     const tail=shortest(target[target.length-1].end,diagonal);if(tail===null)continue;
     const path=pre.concat(mid,target,tail),v=pre.length+mid.length,w=completeWord(path,v),validity=validateWord(w,v,prof);
     if(!validity.conditional_A_v_eleven)continue;
     found.push({length:path.length,v,path,w,validity});
    }
   }
   found.sort((a,b)=>Number(!a.validity.current_six_matches)-Number(!b.validity.current_six_matches)||Number(!a.validity.all_five_clock_matches)-Number(!b.validity.all_five_clock_matches)||a.length-b.length||a.v-b.v||lex(a.w.H,b.w.H));
   if(found.length){const a=found[0];prefixReport.targets.push({G_columns:prof[0],reachable:true,candidate_count:found.length,witness:a.w,validity:a.validity,path:a.path});}
   else prefixReport.targets.push({G_columns:prof[0],reachable:false});
  }
  results.push(prefixReport);
 }
 return {schema:"p196-two-nongrowth-conditional-eleven-finite-models-v1",status:"COMPUTATIONAL_EVIDENCE_CONDITIONAL_ELEVEN_LEAN_PENDING",input_local_counts:input.oldCounts,states:states.length,edges:[...edges.values()].reduce((s,x)=>s+x.length,0),initial_state:START,inherited_prefix_authority:input.fork,accepted_r6_prefix_count:input.prefixes.length,results,qualification:"Complete finite-history models additionally satisfy A(v)=11. No occurrence on the orbit of196 or transfer of the selected Q certificate is asserted. Reachability stores the last F coefficient as well as the six carry bits.",native:0,provider_originals:0,refs:0};
}
if(typeof module!=="undefined")module.exports={buildReport};
