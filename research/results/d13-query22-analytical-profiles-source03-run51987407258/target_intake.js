async function ingestSource03Target(index){
function un(r){while(r?.structuredContent)r=r.structuredContent;return r;}
const K="analytical23_source03_intake:",clone=x=>JSON.parse(JSON.stringify(x));
const save=(new Function("tools","load","store",load(K+"save_function")+";return saveSource03Intake;"))(tools,load,store);
const put=(new Function("tools","load","store",load("p196_put_raw_helper")+";return putRaw;"))(tools,load,store);
const fetch=(new Function("tools","load","store",load("p196_fetch_bound_helper")+";return fetchBound;"))(tools,load,store);
const H=eval("("+load("p196_hash_utf8_function")+")");
const q=load(K+"QUALIFICATION"),a=q.qualified.find(x=>x.index===index);
if(!a||q.status!=="PASS_GENUINE_FIVE_TARGET_PREFIX_BYTES_PENDING")throw Error("No original pass qualification");
let s=clone(load(K+"STATE")),t=s.targets[a.module],cp=load(K+"CHECKPOINT");
if(s.run_id!==51987407258||s.job_id!==160737556770||s.log.requests!==1||!t.genuine_pass_qualified||t.carrier.requests!==0||t.decoder.invocations!==0)throw Error("Original budget not fresh");
const prefix=cp.directory+"/new_objects/target"+index;
t.carrier.status="CONSUMED_PENDING_FIRST_RESPONSE";t.carrier.requests=1;t.carrier.expected=clone(a.carrier);t.carrier.dispatch_status="NOT_YET_DISPATCHED";s.new_carrier_acquisitions++;s.provider_acquisitions++;s.status="ORIGINAL_PREFIX_CUSTODY_IN_PROGRESS";
await save(s,[],"Consume sole analytical SOURCE03 target"+index+" original carrier request before dispatch");
const response=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:a.carrier.blob});
store(K+"CARRIER"+index+":FIRST_TOOL_RESPONSE",response);
const parsed=un(response),text=parsed?.content;
if(typeof text!=="string"){const err=await put(K+"CARRIER"+index+":FIRST_ERROR_RESPONSE",JSON.stringify(response,null,2)+"\n");s=clone(load(K+"STATE"));s.targets[a.module].carrier.status="CLOSED_FAILED_FIRST_RESPONSE_NO_RETRY";s.targets[a.module].carrier.error_response=err;await save(s,[{path:prefix+"/FIRST_RESPONSE_ERROR.json",...err}],"Preserve failed first original carrier response; no retry");throw Error("Original carrier did not return text");}
store(K+"CARRIER"+index+":FIRST_RAW_TEXT",text);
const rawpin=await put(K+"CARRIER"+index,text);
s=clone(load(K+"STATE"));t=s.targets[a.module];t.carrier.raw_identity=rawpin;t.carrier.dispatch_status="RETURNED_ONCE";t.carrier.status="FIRST_RESPONSE_PRESERVED_PENDING_VALIDATION";t.carrier.original_path=a.carrier.path;t.carrier.saved_path=prefix+"/object.olean.gz.b64";
await save(s,[{path:prefix+"/object.olean.gz.b64",...rawpin}],"Preserve sole target"+index+" original carrier bytes before validation");
if(rawpin.blob!==a.carrier.blob||rawpin.sha256!==a.carrier.sha256||rawpin.bytes!==a.carrier.bytes){s=clone(load(K+"STATE"));s.targets[a.module].carrier.status="CLOSED_IDENTITY_FAILURE_NO_RETRY";await save(s,[],"Close first target"+index+" carrier on identity failure");throw Error("Original carrier identity mismatch");}
s=clone(load(K+"STATE"));t=s.targets[a.module];t.carrier.status="CLOSED_EXACT_FIRST_RESPONSE_PRESERVED";t.carrier.identity_verified=true;t.carrier.raw_refetched_for_readback=false;
if(t.decoder.invocations!==0)throw Error("Decoder already consumed");
t.decoder.status="CONSUMED_PENDING_SINGLE_DECODE";t.decoder.invocations=1;t.decoder.source=load(K+"REVIEWED_DECODER_identity");s.new_object_decodes++;
await save(s,[],"Consume sole analytical SOURCE03 target"+index+" byte decode after carrier preservation");
const api=(new Function(load(K+"REVIEWED_DECODER_text")+";return {decoder:originalObjectByteDecoder(),sha256Bytes};"))();
const compressed=api.decoder.base64(text),gzipSha=api.sha256Bytes(compressed),side=load(K+"REPORT:accepted-objects/objects/"+a.module+".json");
store(K+"CARRIER"+index+":COMPRESSED_OBSERVATION",{bytes:compressed.length,sha256:gzipSha});
if(compressed.length!==side.gzip_bytes||gzipSha!==side.gzip_sha256)throw Error("Original compressed bytes mismatch; decode budget remains consumed");
const decoded=api.decoder.gunzip(compressed,side.object_bytes);
const actual={sha256:api.sha256Bytes(decoded.bytes),bytes:decoded.bytes.length,crc32:decoded.crc32,compressed_bytes:decoded.compressed_bytes,deflate_symbols:decoded.deflate_symbols};
store(K+"TARGET"+index+":FIRST_DECODE_OBSERVATION",actual);
const tests={encoded_blob:rawpin.blob===a.carrier.blob,encoded_sha256:rawpin.sha256===side.base64_sha256,encoded_bytes:rawpin.bytes===side.base64_bytes,gzip_sha256:gzipSha===side.gzip_sha256,gzip_bytes:compressed.length===side.gzip_bytes,object_sha256:actual.sha256===side.object_sha256,object_bytes:actual.bytes===side.object_bytes,original_roundtrip_sha256:actual.sha256===side.roundtrip_sha256,original_roundtrip_bytes:actual.bytes===side.roundtrip_bytes,strict_target_object:actual.sha256===a.object.sha256,strict_target_length:actual.bytes===a.object.bytes,gzip_crc32_checked:true};
const receipt={schema:"p196-original-object-byte-intake.v1",status:Object.values(tests).every(Boolean)?"PASS":"FAIL",run_id:s.run_id,run_attempt:1,job_id:s.job_id,source_commit:s.candidate,receipt_commit:s.receipt_commit,target_index:index,module:a.module,qualification:s.metadata_qualification,original_target_record:a.target_record,original_sidecar:a.sidecar,source:a.source,encoded_carrier:{...rawpin,original_path:a.carrier.path,saved_path:prefix+"/object.olean.gz.b64"},gzip:{sha256:gzipSha,bytes:compressed.length},object:actual,tests,decoder_source:load(K+"REVIEWED_DECODER_identity"),original_carrier_requests:1,original_decoder_invocations:1,first_encoded_response_preserved_before_validation:true,original_carrier_refetches:0,old_object_acquisitions:0,old_object_decodes:0,proof_calls:0,method:"Exact retained reviewed pure-JS base64/gzip decoder; CRC32, length, compressed and uncompressed SHA256 checked on the sole original new output."};
const receiptPin=await put(K+"BYTE_TARGET"+index,JSON.stringify(receipt,null,2)+"\n");
await fetch(K+"BYTE_TARGET"+index+"_REMOTE",receiptPin);
s=clone(load(K+"STATE"));t=s.targets[a.module];t.decoder.status=receipt.status==="PASS"?"CLOSED_PASS":"CLOSED_FAILURE_NO_RETRY";t.decoder.byte_receipt=receiptPin;t.decoder.actual_object=actual;t.status=receipt.status==="PASS"?"ACTUAL_ORIGINAL_STRICT_REPLAY_AUDIT_AND_BYTE_PASS":"BYTE_FAILURE_ORIGINAL_CONSUMED";s.status="ORIGINAL_PREFIX_CUSTODY_IN_PROGRESS";
const next=await save(s,[{path:prefix+"/BYTE_RECEIPT.json",...receiptPin}],"Close sole analytical SOURCE03 target"+index+" original object custody "+receipt.status);
if(receipt.status!=="PASS")throw Error("Byte receipt failed without retry");
return{index,module:a.module,status:receipt.status,receipt:receiptPin,object_bytes:actual.bytes,object_sha256:actual.sha256,checkpoint:next.commit,totals:{log:s.original_log_acquisitions,carriers:s.new_carrier_acquisitions,decodes:s.new_object_decodes}};
}