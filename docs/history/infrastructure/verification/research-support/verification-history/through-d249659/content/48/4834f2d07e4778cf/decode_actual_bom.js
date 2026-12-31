const pre="artifact_relay/run52779019395/";
const started=Date.now();
const H=new Function(load("checksum_helper_source"))();
const pako=new Function("var exports={}, module={exports:exports};\n"+load("prepared_decoder/pako_inflate.min.js")+"\nreturn module.exports;")();
const make=new Function(load(pre+"decoder_bom.js"))(),D=make(H,pako);
const E=load(pre+"independent_expected_final");
const logs=E.jobs.map(j=>({job_id:j.job_id,shard_index:j.shard_index,text:load(pre+"export_log/"+j.job_id)}));
const decoded=D.decode(logs,E,load("artifact_relay/http_fix/policy_raw"));
store(pre+"actual_decoder_return",{status:decoded.status,synthetic_only:decoded.synthetic_only,member_count:decoded.files?.length??0,missing_shards:decoded.missing_shards??[],partial_shards:decoded.partial_shards??[],missing_manifest:decoded.missing_manifest??false});
if(decoded.status!=="EXACT_ORIGINAL_MEMBERS"||decoded.synthetic_only||decoded.files.length!==44)throw Error("Actual decode did not return exact44");
const T=new Function(load(pre+"byte_transport.js"))()(H),fastPin=new Function(load(pre+"fast_text_pin.js"))();
const rows=[];
for(const f of decoded.files){
 const bytes=f.data;
 const binary=f.path.endsWith(".gz");
 const content=binary?T.base64(bytes):T.utf8Text(bytes);
 if(!binary){const p=fastPin(H,content,f.pin.bytes);if(p.bytes!==f.pin.bytes||p.sha256!==f.pin.sha256||p.git_blob!==f.pin.git_blob)throw Error("UTF8 original member identity differs:"+f.path);}
 else if(content.length!==4*Math.ceil(f.pin.bytes/3))throw Error("Binary transport length");
 const row={path:f.path,role:f.role,target_path:f.target_path,mode:f.mode,...f.pin,encoding:binary?"base64":"utf-8"};
 store(pre+"member_payload/"+f.path,{content,encoding:row.encoding});
 rows.push(row);f.data=null;
}
const result={...decoded,files:rows,decoder:load(pre+"decoder_bom_pin"),decoder_delta_review:"e5a783f686813f41f50dbacb491e41c6ba14d98d",decoder_envelope_review:load(pre+"decoder_bom_peer_pin"),elapsed_seconds:(Date.now()-started)/1000,independent_expectations:load(pre+"independent_expected_final"),actual_python:false,actual_native:false,actual_ref_mutation:false,original_zip_reacquisition_by_Env:false};
store(pre+"decode_result",result);
store(pre+"decode_result_raw",JSON.stringify(result,null,2)+"\n");
return {status:result.status,elapsed_seconds:result.elapsed_seconds,members:rows.length,generated:rows.filter(x=>x.role==="actual_generated_file").length,raw_bytes:result.totals.selected_raw_bytes,shards:result.verified_shards.length};