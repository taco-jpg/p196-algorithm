function extraBoundaryTailAudit(){
 const records=[];
 for(const[d7,d8]of[[5,10],[6,10],[7,3],[7,4],[7,6]])for(let mask=0;mask<16;mask++){
  const db9=mask&1,ub9=(mask>>>1)&1,rb9=(mask>>>2)&1,qb9=(mask>>>3)&1;
  const db8=Math.floor((d8+db9)/10),dl9=Math.floor(d8/10),u7=2*d7+db8,u8=2*d8+db9-10*(dl9+db8);
  const ub8=Math.floor((u8+ub9)/10),ub7=Math.floor((u7+ub8)/10),ul8=Math.floor(u7/10),ul9=Math.floor((u8+ul8)/10);
  const r7=2*u7+ub8-10*(ul8+ub7),r8=2*u8+ul8+ub9-10*(ul9+ub8),rb8=Math.floor((r8+rb9)/10),rb7=Math.floor((r7+rb8)/10),rl8=Math.floor((r7+1)/10),rl9=Math.floor((r8+rl8)/10);
  const q6=3+rb7,q7=2*r7+1+rb8-10*(rl8+rb7),q8=2*r8+rl8+rb9-10*(rl9+rb8),qb8=Math.floor((q8+qb9)/10),qb7=Math.floor((q7+qb8)/10),qb6=Math.floor((q6+qb7)/10),ql8=Math.floor(q7/10),ql9=Math.floor((q8+ql8)/10);
  const s6=q6+6,s7=q7+q6+qb7-10*(ql8+qb6),s8=q8+q7+ql8+qb8-10*(ql9+qb7),sl7=Math.floor((s6+1)/10),sl8=Math.floor((s7+sl7)/10);
  if(sl7!==1||(![7,8,12,13].includes(s7)&&!(s8===17&&sl8===1)))throw Error("counterexample");
  records.push({d7,d8,db9,ub9,rb9,qb9,u7,u8,r7,r8,q6,q7,q8,s6,s7,s8,sl7,sl8,uses_S8:![7,8,12,13].includes(s7)});
 }
 return{schema:"p196-high-extra-boundary-scalar-v1",status:"DATA_CHECK_NOT_LEAN",cases:80,records,old64_replayed:false,native:0};
}