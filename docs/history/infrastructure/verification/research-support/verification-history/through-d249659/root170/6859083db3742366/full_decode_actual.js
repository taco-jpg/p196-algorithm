const P="run12_recovery/",start=Date.now(),H=new Function(load("checksum_helper_source"))();
const pako=new Function("var exports={},module={exports:exports};\n"+load(P+"pako_inflate.min.js")+"\nreturn module.exports;")();
const D=new Function(load(P+"decoder.js"))()(H,pako),E=load(P+"expected");
const logs=E.jobs.map(j=>({job_id:j.job_id,shard_index:j.shard_index,text:load(P+"log"+String(j.shard_index).padStart(3,"0"))}));
const result=D.decode(logs,E,load(P+"policy.json"));
if(result.status!=="EXACT_ORIGINAL_MEMBERS"||result.synthetic_only||result.files.length!==39)throw Error("Full original39 decode incomplete");
const rows=result.files.map(f=>({path:f.path,role:f.role,target_path:f.target_path,mode:f.mode,...f.pin,encoding:"utf-8",raw_ordinary_blob_publication:f.pin.bytes>16*1024*1024?"NOT_ATTEMPTED_USE_EXACT_ORIGINAL_CARRIER":"PENDING"}));
const report={...result,files:rows,decoder:H.pin(load(P+"decoder.js")),decoder_packet:"be9bfde7f325bdc4f8c3809504ed2effa7c20270",independent_expected:E,elapsed_seconds:(Date.now()-start)/1000,actual_python:false,actual_native:false,actual_ref_mutation:false,original_zip_reacquisition_by_Env:false,original_maintenance_status:"FAILED_MAINTENANCE",original_native_status:"SKIPPED",collector_interruption_preserved:"120510fc1477cdbb64b016a5a6cfb52b3268a7b4"};
store(P+"full_decode_report",report);store(P+"full_decode_report_raw",JSON.stringify(report,null,2)+"\n");
notify({status:report.status,verified_members:rows.length,raw_bytes:report.totals.selected_raw_bytes,elapsed_seconds:report.elapsed_seconds});
const B=new Function(load(P+"byte_transport.js"))()(H);
for(const f of result.files){if(f.pin.bytes<=16*1024*1024){const body=B.utf8Text(f.data);store(P+"member/"+f.path,{body,...f.pin,role:f.role,target_path:f.target_path,mode:f.mode});}f.data=null;}
store(P+"original_members",rows);store(P+"full_text_materialization_complete",true);
return{status:report.status,members:rows.length,raw_bytes:report.totals.selected_raw_bytes,ordinary_text_candidates:rows.filter(x=>x.bytes<=16*1024*1024).length,exact_carrier_required:rows.filter(x=>x.bytes>16*1024*1024),elapsed_seconds:(Date.now()-start)/1000};