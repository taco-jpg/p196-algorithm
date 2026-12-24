function compute() {
const secondRows = [
 [0,7,15,10,1,0,0], [2,7,15,11,1,1,0], [3,7,15,11,1,1,1],
 [4,8,16,12,0,0,0], [5,8,16,12,0,0,1],
 [9,4,9,9,1,1,1], [9,7,14,9,0,1,1], [9,8,17,14,1,0,1],
 [11,8,17,15,1,1,1], [12,9,18,16,0,0,0],
 [13,9,18,16,0,0,1], [14,9,18,17,0,1,0]
];
const traces=[];
for(const [z,a,b,c,h,k,j] of secondRows){
 for(let x=0;x<=18;x++)for(let hn=0;hn<=1;hn++){
  if(Math.floor((x+hn)/10)!==h)continue;
  const y=(x+Math.floor(a/10))%10+(x+hn)%10;
  for(let kn=0;kn<=1;kn++){
   if(Math.floor((y+kn)/10)!==k)continue;
   const v=(y+Math.floor(b/10))%10+(y+kn)%10;
   for(let jn=0;jn<=1;jn++){
    if(Math.floor((v+jn)/10)!==j)continue;
    const w=(v+Math.floor(c/10))%10+(v+jn)%10;
    traces.push({z,a,b,c,h,k,j,x,y,v,w,hn,kn,jn,passesIncomingBound:a<=x+2});
   }
  }
 }
}
const groups=[...new Set(secondRows.map(r=>r[0]))].map(z=>({
 targetSecond:z,
 unfilteredThird:[...new Set(traces.filter(t=>t.z===z).map(t=>t.w))].sort((a,b)=>a-b),
 incomingBoundThird:[...new Set(traces.filter(t=>t.z===z&&t.passesIncomingBound).map(t=>t.w))].sort((a,b)=>a-b)
}));
return {secondRows,traces,groups};
}
console.log(JSON.stringify(compute(), null, 2));
