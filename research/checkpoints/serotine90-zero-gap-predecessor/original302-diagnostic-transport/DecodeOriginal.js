function decodeOriginal302DiagnosticTransport(log,U,spec){
 const need=(x,m)=>{if(!x)throw Error(m);},same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===b.computed_git_blob;
 need(typeof log==="string"&&log.length<=24*1024*1024,"Whole diagnostic log bound");
 const groups=new Map();let chunks=0;
 for(const line of log.split(/\r?\n/)){const marker="ORIGINAL302_RAW_CHUNK ",at=line.indexOf(marker);if(at<0)continue;const body=line.slice(at+marker.length);if(!body.startsWith("{"))continue;
 const r=JSON.parse(body);need(r.schema==="p196-original302-diagnostic-raw-chunk-v1","Chunk schema");
 need(typeof r.member==="string"&&!r.member.startsWith("/")&&!r.member.includes("\\")&&!r.member.includes("\0")&&r.member.split("/").every(x=>x&&x!=="."&&x!==".."),"Member path");
 need(Number.isSafeInteger(r.parts)&&r.parts>=1&&r.parts<=4096&&Number.isSafeInteger(r.part)&&r.part>=1&&r.part<=r.parts,"Part count");
 need(Number.isSafeInteger(r.whole_record.bytes)&&r.whole_record.bytes>=0&&r.whole_record.bytes<=spec.limits.raw_file_bytes,"Whole file bound");
 const raw=U.decodeCanonicalBase64(r.base64);need(same(U.rawIdentity(raw),r.chunk_record),"Chunk identity");
 let g=groups.get(r.member);if(!g){g={record:r.whole_record,parts:r.parts,rows:[]};groups.set(r.member,g);}
 need(g.parts===r.parts&&same(g.record,r.whole_record)&&r.part===g.rows.length+1,"Chunk order or identity");
 g.rows.push({part:r.part,offset:r.offset,raw});chunks++;need(groups.size<=512&&chunks<=8192,"Export size");
 }
 const files=[];for(const [member,g] of groups){need(g.rows.length===g.parts,"Missing chunk");const raw=new Uint8Array(g.record.bytes);let offset=0;
 for(const r of g.rows){need(r.offset===offset&&offset+r.raw.length<=raw.length,"Chunk gap or overlap");raw.set(r.raw,offset);offset+=r.raw.length;}
 need(offset===raw.length&&same(U.rawIdentity(raw),g.record),"Whole file identity");let body=null;try{body=U.utf8Decode(raw);}catch(_){}
 files.push({member,record:g.record,body,base64:body===null?U.encodeCanonicalBase64(raw):null});
 }
 need(files.length>0,"No original raw bytes exported");return {schema:"p196-original302-diagnostic-decoded-v1",status:"AUTHENTICATED_RAW_BYTES_ONLY",files,chunks,native_acceptance:false};
}
