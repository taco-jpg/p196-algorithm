function checkPhase20Coupling() {
const out=[];
for(const P of [11,13]){
 const rows=[];
 for(const q of [3,12])for(const r of [5,14])for(const s of [2,11])for(const u of [7,16])for(let v=0;v<=18;v++)for(let w=0;w<=18;w++)for(let e=0;e<=1;e++){
  const xs=[12,15,9,3,q,r,s,u,v,w],L=[1],H=Array(11);H[10]=e;
  for(let i=0;i<10;i++)L.push(Math.floor((xs[i]+L[i])/10));
  for(let i=9;i>=0;i--)H[i]=Math.floor((xs[i]+H[i+1])/10);
  const ys=Array.from({length:9},(_,i)=>(xs[i+1]+L[i+1])%10+(xs[i]+H[i+1])%10);
  if(ys.slice(0,8).join(",")!==[9,5,13,6,8,7,9,P].join(","))continue;
  for(let f=0;f<=1;f++){
   if(Math.floor((ys[8]+f)/10)!==1)continue;
   if(w===9&&L[10]===1&&e===0&&f!==1)continue;
   if(w===9&&L[10]===0&&e===1&&f!==0)continue;
   rows.push({source:xs,source_outer_carry:e,target_ninth:ys[8],target_ninth_carry:f,low_tenth:L[10],high_ninth:H[9]});
  }
 }
 out.push({P,count:rows.length,prior_ninth_values:[...new Set(rows.map(x=>x.source[8]))].sort((a,b)=>a-b),target_pairs:[...new Set(rows.map(x=>x.target_ninth+","+x.target_ninth_carry))].sort(),rows});
}
return out;
}
if(typeof module!=="undefined")module.exports={checkPhase20Coupling};
