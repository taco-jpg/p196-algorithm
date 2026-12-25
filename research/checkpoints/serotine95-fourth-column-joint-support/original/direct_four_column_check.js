function prefix4(q,g,b) {
 const hi=[0,0,0,0,b],lo=[0,0,0,0,0];
 for(let j=3;j>=0;j--)hi[j]=Math.floor((q[j]+hi[j+1])/10);
 if(hi[0]!==g)return null;
 for(let j=0;j<4;j++)lo[j+1]=Math.floor((q[j]+lo[j])/10);
 const next=g===0?q.map((x,j)=>(x+lo[j])%10+(x+hi[j+1])%10):
 [1+(q[0]+lo[0])%10,...[1,2,3].map(j=>(q[j]+lo[j])%10+(q[j-1]+hi[j])%10)];
 return {next,hi,lo};
}
function directFourColumnCheck(){
 const clock=[0,1,0,1,0,0,1,0,0];
 const required=[[7,4,9],[14,8,18],[5,13,17],[11,7,16],[2,9,14],[5,9,9],[11,9,9]];
 const accepted=[],prefix6=[];
 for(let x=0;x<19;x++)for(let mask=0;mask<512;mask++){
  let q=[7,4,9,x],ok=true;
  const rows=[q],cuts=[];
  for(let t=0;t<9;t++){
   const b=(mask>>t)&1;
   const r=prefix4(q,clock[t],b);
   if(!r){ok=false;break;}
   q=r.next;
   if(t+1<required.length&&required[t+1].some((v,j)=>q[j]!==v)){ok=false;break;}
   cuts.push(b);rows.push(q);
  }
  if(ok&&q.every(v=>v<=9))accepted.push({initial:x,mask,rows,higher_cuts:cuts});
 }
 return {status:"INDEPENDENT_FORMULA_CHECK_ONLY_NOT_LEAN",enumerated:19*512,accepted};
}
