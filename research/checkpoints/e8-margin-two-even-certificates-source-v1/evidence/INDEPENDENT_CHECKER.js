function independentlyEnumerateResidualRows(requests) {
 const floor=Math.floor, buckets=Array.from({length:8},()=>[]), codes=new Set();
 for(let a2=0;a2<=18;a2++)for(let a3=0;a3<=18;a3++)for(let b=0;b<256;b++){
  const t=[a2,floor(b/128)%2,floor(b/64)%2,a3,floor(b/32)%2,floor(b/16)%2,floor(b/8)%2,floor(b/4)%2,floor(b/2)%2,b%2];
  const code=4864*t[0]+2432*t[1]+1216*t[2]+64*t[3]+32*t[4]+16*t[5]+8*t[6]+4*t[7]+2*t[8]+t[9];
  codes.add(code);buckets[t[1]+2*t[4]+4*t[6]].push({t,code});
 }
 if(codes.size!==92416||Math.max(...codes)!==92415)throw Error("Incomplete bounded catalog");
 const rows=[];
 for(const req of requests){
  const s=req.state,d=req.label,p4s=(s[3]+s[4])%10+(s[3]+s[5])%10;
  const l2=floor((s[0]+s[1])/10),l3=floor((s[3]+s[4])/10),l4=floor((p4s+s[6])/10);
  const targets=[];
  if(l2<=1&&l3<=1&&l4<=1)for(const {t,code} of buckets[l2+2*l3+4*l4]){
    if(s[2]!==floor((s[0]+t[2])/10))continue;
    if(s[3]!==(t[0]+t[1])%10+(s[0]+t[2])%10)continue;
    if(s[5]!==floor((t[3]+t[5])/10))continue;
    if(s[7]!==floor((p4s+t[7])/10))continue;
    const p4t=(t[3]+t[4])%10+(t[3]+t[5])%10;
    const p5=(p4t+t[6])%10+(p4s+t[7])%10;
    if(t[8]!==floor((p5+s[8])/10))continue;
    if(s[9]!==floor((p5+t[9])/10))continue;
    if(((p5+s[8])%10+(p5+t[9])%10)%9!==d)continue;
    targets.push(code);
  }
  targets.sort((a,b)=>a-b);
  rows.push({source:req.source,label:d,targets});
 }
 return {catalog_count:codes.size,catalog_bucket_counts:buckets.map(x=>x.length),rows};
}