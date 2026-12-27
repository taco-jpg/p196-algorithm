function enumerateHigh17Thirteenth(){
 const rows=[];
 for(const mode of [5,6]){
  const low=[0,1,0,mode===5?0:1,1,1],incoming=[mode===5?0:1,mode===5?1:0,mode===5?1:0,null,0,0];
  const qPrevious=mode===5?3:12,qPreviousBack=mode===5?0:1;
  for(let d=0;d<=18;d++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++)for(let qb=0;qb<=1;qb++)for(let sb=0;sb<=1;sb++)for(let vb=0;vb<=1;vb++){
   if(Math.floor((d+db)/10)!==incoming[0])continue;
   const dl=Math.floor(d/10),u=2*d+db-10*(dl+incoming[0]);
   if(u<0||u>18||Math.floor((u+ub)/10)!==incoming[1])continue;
   const ul=Math.floor((u+1)/10),r=2*u+1+ub-10*(ul+incoming[1]);
   if(r<0||r>18||Math.floor((r+rb)/10)!==incoming[2])continue;
   const rl=Math.floor(r/10),q=2*r+rb-10*(rl+incoming[2]);
   if(q<0||q>18)continue;
   const qback=Math.floor((q+qb)/10),ql=Math.floor((q+low[3])/10);
   if(Math.floor((qPrevious+qback)/10)!==qPreviousBack)continue;
   const s=q+qPrevious+low[3]+qback-10*(ql+qPreviousBack);
   if(s<0||s>18||Math.floor((s+sb)/10)!==0||s%5===2||s%5===3)continue;
   const sl=Math.floor((s+1)/10),v=2*s+1+sb-10*sl;
   if(v<0||v>18||Math.floor((v+vb)/10)!==0)continue;
   rows.push({mode,d,u,r,q,s,v,after_back:[db,ub,rb,qb,sb,vb],qback,after_low:[dl,ul,rl,ql,sl,Math.floor((v+1)/10)]});
  }
 }
 return{schema:"p196-high17-thirteenth-local-ports-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",rows};
}