function(frames,H,spec,head,task){
 const checks=[];const ok=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error("DATA08 intake "+id);};
 ok("unique_complete_frame_envelope",frames.length>=3&&frames[0].event==="BEGIN"&&frames.at(-1).event==="END"&&frames.slice(1,-1).every(x=>x.event==="CHUNK"));
 const start=frames[0],end=frames.at(-1),m=start.manifest;
 ok("canonical_manifest_digest",H.sha256bytes(H.utf8(H.canon(m)))===start.manifest_sha256&&end.manifest_sha256===start.manifest_sha256);
 ok("fixed_original_scope",H.canon(m.spec)===H.canon(spec)&&m.current_head===head&&H.canon(m.task)===H.canon(task));
 ok("strict_data_boundary",m.status==="PASS_DATA_ONLY_ORIGINAL_FAILURE"&&m.native_runs===0&&m.provider_runs===0&&m.git_writes===0&&m.proof_admission===false);
 ok("archive_identity",m.original_archive.bytes===spec.artifact_bytes&&m.original_archive.sha256===spec.artifact_sha256);
 ok("raw_original_receipt_custody",Number.isInteger(m.original_receipt.bytes)&&m.original_receipt.bytes>0&&m.original_receipt.bytes<=spec.receipt_max_bytes&&/^[a-f0-9]{64}$/.test(m.original_receipt.sha256)&&/^[a-f0-9]{40}$/.test(m.original_receipt.git_blob_sha1));
 ok("two_expected_files",m.files.length===2&&m.files[0].path==="public/LEAN_VERIFICATION.redacted.json"&&m.files[0].role==="complete_original_failed_public_receipt"&&m.files[1].path===spec.log_suffix&&m.files[1].role==="complete_original_failed_compile_log");
 function b64(s){if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);}return out;}
 let cursor=1,totalChunks=0;const files=[];
 for(let f=0;f<m.files.length;f++){const inv=m.files[f],bytes=[];ok("file_"+f+"_chunk_count",inv.chunks===Math.ceil(inv.bytes/32768));for(let j=0;j<inv.chunks;j++){const x=frames[cursor++];ok("file_"+f+"_chunk_"+j+"_sequence",x?.event==="CHUNK"&&x.file===f&&x.index===j);const raw=b64(x.base64);ok("file_"+f+"_chunk_"+j+"_pin",raw.length===x.raw_bytes&&raw.length===Math.min(32768,inv.bytes-32768*j)&&H.sha256bytes(raw)===x.sha256);for(const z of raw)bytes.push(z);totalChunks++;}ok("file_"+f+"_complete_byte_sha",bytes.length===inv.bytes&&H.sha256bytes(bytes)===inv.sha256);const textBody=decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));const pin=H.fingerprint(textBody);ok("file_"+f+"_complete_git_pin",pin.bytes===inv.bytes&&pin.git_blob_sha1===inv.git_blob_sha1);files.push({...inv,text:textBody});}
 ok("complete_end_counts",cursor===frames.length-1&&end.files===files.length&&end.chunks===totalChunks);
 ok("exact_original_log",files[1].bytes===spec.log_bytes&&files[1].sha256===spec.log_sha256);
 ok("qualified_redaction_record",Array.isArray(m.redaction_changes)&&m.redaction_changes.every(x=>Array.isArray(x.original_json_character_span)&&x.original_json_character_span.length===2&&/^[a-f0-9]{64}$/.test(x.original_url_sha256)&&/^https:\/\//.test(x.public_url)&&!/[?#]/.test(x.public_url)));
 return {schema:"p196-root-data08-complete-recovery-intake-v1",status:"PASS_COMPLETE_ORIGINAL_FAILURE_RECOVERY",checks,comparison_count:checks.length,manifest:m,files};
}
