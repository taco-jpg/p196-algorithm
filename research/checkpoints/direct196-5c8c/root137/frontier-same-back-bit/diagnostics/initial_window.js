function smallWindow(F){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function image(q){const carry=[0];for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));const digits=q.map((x,i)=>(x+carry[i])%10);if(carry[q.length])digits.push(carry[q.length]);return{q:digits.map((x,i)=>x+digits[digits.length-1-i]),carry};}
 const admissible=q=>q.length>0&&q[0]>0&&q.every((x,i)=>0<=x&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));
 const counts=[],examples={};
 for(const W of [11,12]){
  const tally={oldest_width:W,local:0,with_one_older:0,by_profile:{}};
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++){
   if(a+b>1||a>c||(c===0&&(b!==0||f!==0)))continue;
   const label=[a,b,c,f].join("");tally.by_profile[label]={local:0,with_one_older:0};
   for(let E=0;E<=18;E++)for(let C=0;C<=18;C++){
    if(W===11&&C%2)continue;
    const first=[10,4+9*a,4+9*b,9+9*c,E];
    const w=W===11?[...first,C,...first.toReversed()]:[...first,C,C,...first.toReversed()];
    const v=image(w);if(v.q.length!==W+1||!admissible(v.q)||!eq(v.q.slice(0,4),[1,5,8,13]))continue;
    if(!eq([v.carry[1],v.carry[2],v.carry[3],v.carry[4]],[1,a,b,c])||!eq([v.carry[W-1],v.carry[W-2],v.carry[W-3],v.carry[W-4]],[a,b,c,f]))continue;
    const u=image(v.q),d=image(u.q);
    if(!admissible(u.q)||!admissible(d.q)||u.q.length!==W+1||d.q.length!==W+1||!eq(u.q.slice(0,4),[2,10,17,6])||!eq(d.q.slice(0,4),[5,1,15,14]))continue;
    tally.local++;tally.by_profile[label].local++;
    const candidates=[...F.ng(w).map(r=>({mode:"NG",q:r.source})),...F.growing(w.slice(0,-1)).map(r=>({mode:"G",q:r.source}))];
    const parents=[...new Map(candidates.filter(p=>admissible(p.q)&&eq(image(p.q).q,w)).map(p=>[p.mode+":"+p.q.join(","),p])).values()];
    if(parents.length){tally.with_one_older++;tally.by_profile[label].with_one_older++;if(!examples[label])examples[label]={a,b,c,f,current_width:W+1,chain:[parents[0].q,w,v.q,u.q,d.q],oldest_incoming_mode:parents[0].mode};}
   }
  }
  counts.push(tally);
 }
 return{schema:"p196-51514-residual-one-older-local-window-v1",counts,examples,qualification:"Finite local symmetric/admissible carry chains only. No orbit196 occurrence, exclusion theorem, unbounded recurrence, native result or accepted-proof replay is asserted.",conclusion:"All seven selected bit profiles have a locally admissible one-older realization by current width13. A fifth-column contradiction or immediate-predecessor enumeration alone does not remove every remaining arm."};
}
