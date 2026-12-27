/* Decode the exact COPY239_DIAGNOSTIC raw protocol. No provider or native actions. */
function decodeCopy239Diagnostic(log, U, expectedLog) {
  const need=(p,m)=>{if(!p)throw Error("Copy239Diagnostic: "+m);};
  const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.computed_git_blob)===(b.git_blob??b.computed_git_blob);
  const record=r=>{need(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&r.bytes<=262144&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob??r.computed_git_blob),"record");return {bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.git_blob??r.computed_git_blob};};
  const safe=p=>typeof p==="string"&&p.length>0&&p.length<=1024&&!p.startsWith("/")&&!/[\\\x00-\x1f]/.test(p)&&!p.split("/").some(x=>!x||x==="."||x==="..");
  U.assertIdentity(U.rawIdentity(U.utf8Encode(log,1048576)),expectedLog);
  const states=new Map();let summary=null,total=0,chunks=0;
  for(const line0 of log.split("\n")){
    const line=line0.replace(/\r$/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
    const m=/^(COPY239_DIAGNOSTIC_[A-Z_]+) (.*)$/.exec(line);if(!m)continue;
    need(m[2].length<=131072,"line cap");const row=U.parseLosslessJSON(m[2]).value,tag=m[1];
    if(tag==="COPY239_DIAGNOSTIC_EXPORT_COMPLETE"){need(summary===null,"duplicate summary");summary=row;continue;}
    need(summary===null,"raw frame after summary");need(safe(row.member),"member path");
    if(tag==="COPY239_DIAGNOSTIC_RAW_BEGIN"){
      need(!states.has(row.member)&&states.size<64,"duplicate/cap");const rec=record(row.record);
      need(row.chunks===Math.ceil(rec.bytes/16384),"chunk count");
      need(row.qualification==="ORIGINAL_BYTES_DIAGNOSTIC_ONLY_NO_NEW_ACCEPTANCE","qualification");
      states.set(row.member,{member:row.member,record:rec,count:row.chunks,next:0,offset:0,parts:[],complete:false});
    }else if(tag==="COPY239_DIAGNOSTIC_RAW_CHUNK"){
      const s=states.get(row.member);need(s&&!s.complete,"no live begin");
      need(row.index===s.next&&row.offset===s.offset&&row.index<s.count,"sequence");
      const b=U.decodeCanonicalBase64(row.base64);need(b.length===row.bytes&&b.length===Math.min(16384,s.record.bytes-s.offset)&&b.length>0,"chunk size");
      total+=b.length;chunks++;need(total<=524288&&chunks<=128,"aggregate cap");s.parts.push(b);s.offset+=b.length;s.next++;
    }else if(tag==="COPY239_DIAGNOSTIC_RAW_COMPLETE"){
      const s=states.get(row.member);need(s&&!s.complete&&eq(s.record,record(row.record))&&row.chunks===s.count,"complete binding");
      need(s.next===s.count&&s.offset===s.record.bytes,"incomplete body");const b=new Uint8Array(s.record.bytes);let p=0;for(const part of s.parts){b.set(part,p);p+=part.length;}
      U.assertIdentity(U.rawIdentity(b),s.record);s.base64=U.encodeCanonicalBase64(b);s.complete=true;delete s.parts;
    }else throw Error("Unknown diagnostic marker "+tag);
  }
  need(summary&&summary.status==="SEVEN_ORIGINAL_FILES_RECOVERED_DIAGNOSTIC_ONLY"&&summary.new_native_acceptance===false,"summary status");
  need(summary.files===13&&states.size===13&&summary.original_files===7,"exact13/7");
  const files=Array.from(states.values()).map(s=>{need(s.complete,"unclosed member");return {member:s.member,record:s.record,base64:s.base64};});
  const find=p=>{const f=files.find(x=>x.member===p);need(f,"missing "+p);return f;};
  const read=p=>U.parseLosslessJSON(U.utf8Decode(U.decodeCanonicalBase64(find(p).base64))).value;
  const zip=find("original/failed-copy-artifact.zip");need(zip.record.bytes===85112&&zip.record.sha256==="47e25d21df18b23ca1feed1df7218913be045c7287a66c17d42b059f25a5ce71","original ZIP identity");
  const custodyFile=find("output-custody.json");need(eq(custodyFile.record,summary.custody_record),"output custody identity");
  const custody=read("output-custody.json"),result=read("diagnostic-result.json"),original=read("original/files/artifact-bindings.json");
  for(const f of files)if(f.member!=="output-custody.json"){need(custody.files[f.member]&&eq(f.record,custody.files[f.member]),"custody member "+f.member);}
  need(files.filter(f=>f.member.startsWith("original/files/")).length===7,"complete seven originals");
  const expectedCounts={current_attempt_job_metadata:1,current_primary_archive_endpoint:0,current_primary_metadata:0,current_primary_storage_transfer:0,historical_archive_endpoints:0,historical_metadata:0};
  need(U.equalLosslessValues(original.request_counts,expectedCounts),"original counters differ");
  need(original.error.type==="Rejected"&&original.error.message==="Wrong primary first-intake clearance","original error differs");
  need(original.status==="FAILED_COPY_NOT_ACCEPTANCE"&&original.new_native_acceptance===false,"original status");
  need(original.actual.source_commit==="09611c0f147f6101d21ac1796c6f7911b26f99ee"&&original.actual.run_id===52063155388&&original.actual.job_id===160980630104&&original.actual.attempt===1,"original execution");
  need(result.status===summary.status&&result.cause_inferred===false&&result.new_native_acceptance===false,"result status");
  need(U.equalLosslessValues(summary.request_counts,{failed_copy_artifact_endpoint:1,failed_copy_storage_transfer:1,original_attempt_jobs:1}),"diagnostic counters");
  return {schema:"p196-copy239-diagnostic-original-decoded-v1",status:"EXACT13_ORIGINAL_ERROR_AND_COUNTERS_RECOVERED",log:expectedLog,raw_files:files.length,raw_bytes:total,chunks,files,summary,original_final_custody:original,provider_actions_by_decoder:0,native_acceptance:false};
}
