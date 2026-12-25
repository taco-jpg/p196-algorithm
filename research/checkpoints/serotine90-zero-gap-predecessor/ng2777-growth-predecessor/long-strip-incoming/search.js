function incomingNongrowthControl(target){
 const L=target.length,h=Math.floor(L/2);if(L%2!==1)throw Error("odd width required");
 let cur=new Map([["0,0",{low:0,high:0,path:[]}]]),counts=[];
 for(let i=0;i<=h;i++){
  const next=new Map();
  for(const v of cur.values())for(let x=0;x<=18;x++)for(let b=0;b<2;b++){
   if(Math.floor((x+b)/10)!==v.high)continue;
   if((x+v.low)%10+(x+b)%10!==target[i])continue;
   if(i===h&&(x%2!==0||b!==v.low))continue;
   const a=Math.floor((x+v.low)/10),k=a+","+b;
   if(!next.has(k))next.set(k,{low:a,high:b,path:v.path.concat(x)});
  }cur=next;counts.push({i,states:cur.size});if(cur.size===0)break;
 }
 return {width:L,counts,candidates:Array.from(cur.values()).map(v=>({...v,columns:v.path.concat(v.path.slice(0,-1).reverse())}))};
}
