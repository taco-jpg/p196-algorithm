function packFibreContinuation(result) {
 const r=JSON.parse(JSON.stringify(result)),p=r.continuation&&r.continuation.partialFibre;
 if(!p)return {schema:"LOSSLESS_FIBRE_MEMO_RANGE_V1",result:r};
 const bank=[],index=new Map();
 function enc(s){
  if(index.has(s))return index.get(s);
  const xs=s===""?[]:s.split(",").map(Number),parts=[];
  for(let i=0;i<xs.length;){let j=i+1;while(j<xs.length&&xs[j]===xs[j-1]+1)j++;
   parts.push(xs[i].toString(36)+(j>i+1?":"+ (j-i).toString(36):""));i=j;}
  const n=bank.length;index.set(s,n);bank.push(parts.join(","));return n;
 }
 const memo=p.memo.map(([key,words])=>{const slash=key.indexOf("/"),bar=key.indexOf("|");
  const n=Number(key.slice(0,slash)),allowed=enc(key.slice(slash+1,bar)),clauses=key.slice(bar+1);
  return [[n,allowed,...(clauses?clauses.split(";").map(enc):[])],words];
 });
 delete p.memo;p.range_set_bank=bank;p.encoded_memo=memo;
 return {schema:"LOSSLESS_FIBRE_MEMO_RANGE_V1",result:r};
}
function unpackFibreContinuation(archive) {
 if(archive.schema!=="LOSSLESS_FIBRE_MEMO_RANGE_V1")throw Error("Fibre archive schema");
 const r=JSON.parse(JSON.stringify(archive.result)),p=r.continuation&&r.continuation.partialFibre;
 if(!p||!p.encoded_memo)return r;
 const bank=p.range_set_bank.map(s=>{const xs=[];for(const z of s?s.split(","):[]){const [a,b]=z.split(":"),n=parseInt(a,36),len=b?parseInt(b,36):1;for(let j=0;j<len;j++)xs.push(n+j);}return xs.join(",");});
 p.memo=p.encoded_memo.map(([v,words])=>[v[0]+"/"+bank[v[1]]+"|"+v.slice(2).map(i=>bank[i]).join(";"),words]);
 delete p.range_set_bank;delete p.encoded_memo;return r;
}
