function earlierPhaseSixSevenProjection(){
 const hi=(r,tail)=>{const h=Array(r.length+1);h[r.length]=tail;for(let j=r.length-1;j>=0;j--)h[j]=Math.floor((r[j]+h[j+1])/10);return h};
 const lo=(r,head)=>{const l=[head];for(let j=0;j<r.length;j++)l[j+1]=Math.floor((r[j]+l[j])/10);return l};
 const map=new Map();
 for(let v=3;v<=18;v++)for(let u=0;u<=18;u++)for(let x=0;x<=18;x++)for(let tail6=0;tail6<2;tail6++){
  const r6=[0,v,u,x],h6=hi(r6,tail6),l6=lo(r6,1);
  const r7=r6.map((a,j)=>(a+l6[j])%10+((j===0?9:r6[j-1])+h6[j])%10);
  if(r7[0]!==10)throw Error("seam mismatch");
  const l7=lo(r7,0);
  for(let tail7=0;tail7<2;tail7++){
   const h7=hi(r7,tail7);
   if(h7[1]!==0)continue;
   const r8=r7.slice(1).map((a,j)=>(a+l7[j+1])%10+(a+h7[j+2])%10);
   if(r8[2]!==18)continue;
   const key=r8.slice(0,2).join(",");
   if(!map.has(key))map.set(key,{a:r8[0],b:r8[1],r6,r7,r8,h6,l6,h7,l7});
  }
 }
 return {scope:"Necessary scalar projection at current cells8..11 only; width4 sufficient; actual fourth phase8 cell is a separate supplied premise.",pairs:[...map.values()].sort((x,y)=>x.a-y.a||x.b-y.b)};
}
