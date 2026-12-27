function enumerateHigh17S11(input){
 const rows=[],inside=x=>x>=0&&x<=18;
 for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++)for(let qb=0;qb<=1;qb++)for(let sb=0;sb<=1;sb++)for(let vb=0;vb<=1;vb++){
  const u=3+db,r=2*u+ub;if(Math.floor((r+rb)/10)!==0)continue;
  const q=2*r+1+rb-10*Math.floor((r+1)/10),bq=Math.floor((q+qb)/10);
  const s=q+8+bq-10*Math.floor((q+1)/10),bs=Math.floor((s+sb)/10);
  const v=2*s+1+sb-10*(Math.floor((s+1)/10)+bs),bv=Math.floor((v+vb)/10);
  if(![u,r,q,s,v].every(inside))continue;
  const precedingGuard=2*(1+bs)+(1+bv)<=5;
  const currentGuard=s%5!==2&&s%5!==3;
  if(precedingGuard&&currentGuard)rows.push({db,ub,rb,qb,sb,vb,u,r,q,s,v,bq,bs,bv});
 }
 return {schema:"p196-high17-S11-local-data-v1",status:"COMPUTATIONAL_LOCAL_RELAXATION_ONLY",input,count:rows.length,rows};
}