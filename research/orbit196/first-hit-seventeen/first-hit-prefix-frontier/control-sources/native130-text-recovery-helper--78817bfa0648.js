async function recoverText130(path){
const key="Native130TextRecord:"+path,old=load(key);if(old)return old;
const H=eval("("+load("RootHFunction")+")"),getContent=eval("("+load("getContentFunction")+")"),fetchExact=eval("("+load("rootFetchRawUnverifiedFunction")+")");
const entry=load("Native130ArtifactRecoveryReceipt").catalog.find(e=>e.row.path===path);if(!entry||entry.row.encoding!=="utf-8")throw Error("text record required");
const same=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;let offset=0;
for(const part of entry.record_parts){if(part.start!==offset||part.end_exclusive-part.start!==part.pin.bytes)throw Error("wire offset");offset=part.end_exclusive;}
if(offset!==entry.row.record.bytes)throw Error("wire length");
const settled=await Promise.allSettled(entry.record_parts.map(p=>fetchExact(p.pin)));
if(settled.some(x=>x.status!=="fulfilled"))throw Error("record transport "+path+" "+settled.filter(x=>x.status!=="fulfilled").map(x=>String(x.reason)).join("; "));
const wire=settled.map(x=>x.value).join("");if(!same(H(wire),entry.row.record))throw Error("wire identity");
const record=JSON.parse(wire);if(record.path!==path||record.encoding!=="utf-8"||!same(record.raw,entry.row.raw)||!same(H(record.data),entry.row.raw))throw Error("original raw identity");
const out={row:entry.row,record,pin:entry.row.record,retrieval:"PRESERVED_ORIGINAL_ARTIFACT_WIRE_AND_RAW_VERIFIED",transport_pin:null};store(key,out);
const completed=load("Native130TextRecoveryPaths")||[];if(!completed.includes(path)){completed.push(path);store("Native130TextRecoveryPaths",completed);}return out;
}