function parseNativeEvidence(log){
const out={},pending=new Map();let total=0;
for(const line of log.split("\n")){
 const m=line.match(/FFBA_EVIDENCE_(FRAME|CHUNK|END) (.+)$/);if(!m)continue;
 const v=JSON.parse(m[2]),k=v.label;if(typeof k!=="string")throw Error("Missing frame label");
 if(m[1]==="FRAME"){
  if(pending.has(k)||out[k]||v.status!=="BEGIN"||v.encoding!=="base64"||v.chunk_bytes!==12288||v.exact!==true||v.redactions!==0||!sameIdentity(v.original,v.published)||!Number.isSafeInteger(v.published.bytes)||v.published.bytes<0)throw Error("Invalid original frame "+k);
  total+=v.published.bytes;if(total>16777216)throw Error("Aggregate frame bound");pending.set(k,{meta:v,bytes:[]});
 }else if(m[1]==="CHUNK"){
  const p=pending.get(k);if(!p)throw Error("Chunk without begin");const b=decode64(v.base64);
  if(v.offset!==p.bytes.length||b.length>12288||b.length!==Math.min(12288,p.meta.published.bytes-p.bytes.length))throw Error("Chunk length or offset");
  for(const x of b)p.bytes.push(x);
 }else{
  const p=pending.get(k);if(!p)throw Error("End without begin");const identity=binaryIdentity(p.bytes);
  if(!sameIdentity(identity,p.meta.original)||!sameIdentity(identity,p.meta.published)||!sameIdentity(identity,v.published))throw Error("Frame identity "+k);
  const raw=utf8Text(p.bytes);let data;try{data=JSON.parse(raw);}catch{}
  out[k]={raw,identity,data,meta:p.meta};pending.delete(k);
 }
}
if(pending.size)throw Error("Unfinished evidence frames");return out;
}