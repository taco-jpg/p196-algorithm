async function recoverObjects(start,count){
const H=eval("("+load("RootHFunction")+")"),getContent=eval("("+load("getContentFunction")+")"),fetchExact=eval("("+load("rootFetchRawUnverifiedFunction")+")"),recover=eval("("+load("RootRecoverPreserved165RowFunction")+")"),receipt=load("Native165ArtifactRecoveryReceipt"),objects=receipt.object_carriers.slice(start,start+count),same=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes,out=[];
for(const obj of objects){
 const old=(load("Native165ObjectCarriers")||[]).find(x=>x.path===obj.path);if(old){out.push({path:obj.path,already_verified:true});continue;}
 const r=await recover(obj.path);if(r.record.encoding!=="base64"||!same(H(r.record.data),obj.carrier)||!same(r.row.raw,obj.object))throw Error("object carrier binding");
 const parts=obj.carrier_parts||[{start:0,end_exclusive:obj.carrier.bytes,pin:obj.carrier}];let offset=0;
 for(const p of parts){if(p.start!==offset||p.end_exclusive-p.start!==p.pin.bytes)throw Error("noncontiguous carrier parts");offset=p.end_exclusive;}
 if(offset!==obj.carrier.bytes)throw Error("carrier byte count");
 for(let at=0;at<parts.length;at+=6){const group=parts.slice(at,at+6),rr=await Promise.allSettled(group.map(p=>fetchExact(p.pin)));for(let i=0;i<rr.length;i++){if(rr[i].status!=="fulfilled")throw Error("carrier part retrieval "+obj.path);if(rr[i].value!==r.record.data.slice(group[i].start,group[i].end_exclusive))throw Error("carrier part differs from preserved exact original data");}}
 const verified={...obj,carrier_parts:parts,full_original_record_verified:true,decoded_raw_object_hash_verified:true,all_literal_carrier_parts_independently_verified:true,record:r.row.record,raw_hash_verification:"RootBinaryHFunction on decoded preserved original base64"};
 const cs=load("Native165ObjectCarriers")||[];cs.push(verified);store("Native165ObjectCarriers",cs);
 const all=load("Native165RecoveredRecords"),i=all.findIndex(x=>x.row.path===obj.path);all[i]={...r,body:null,record:{...r.record,data:undefined,data_omitted_after_full_verification:true},object_verification:verified};store("Native165RecoveredRecords",all);
 out.push({path:obj.path,object:obj.object,carrier:obj.carrier,parts:parts.length,whole_carrier_published:obj.whole_carrier_published});
}return{objects:out,total_verified:load("Native165ObjectCarriers")?.length};
}