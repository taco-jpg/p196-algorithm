function suffixThreeSources(base, repairRaw, reviewRaw) {
 const P=pinText,J=v=>JSON.stringify(v,null,2)+"\n",B=v=>typeof v==="string"?v:v.content;
 const original=base.payload_files,files={...original},recipes=[];
 function set(path,value,label){const before=Object.hasOwn(files,path)?files[path]:null;files[path]=value;recipes.push({path,label,before:before===null?null:P(before),after:P(value),before_text:before,after_text:value});}
 function replace(path,before,after,label,count=1){const raw=files[path];if(raw.split(before).length-1!==count)throw Error(label+" exact count differs");set(path,raw.split(before).join(after),label);}
 const repair=JSON.parse(repairRaw),review=JSON.parse(reviewRaw),module=repair.module;
 const input=JSON.parse(original["input.json"]),authority=JSON.parse(original["SOURCE_AUTHORITIES.json"]);
 const index=input.modules.findIndex(row=>row.module===module);if(index!==1)throw Error("Expected EightOne at original index1");
 const source=B(repair.files["source/ElevenFiveFourMirroredEightOneIncoming.lean"]),audit=B(repair.files["ImportedAudit.lean.txt"]),metadata=JSON.parse(B(repair.files["CURRENT_ENDPOINTS.json"]));
 if(J(P(source))!==J(repair.source)||J(P(audit))!==J(repair.audit)||J(review.source)!==J(P(source))||J(review.audit)!==J(P(audit)))throw Error("Current source/audit/review mismatch");
 const item=JSON.parse(J(authority.modules[index])),row=JSON.parse(J(input.modules[index]));
 const origin={packet_blob:P(repairRaw).git_blob,packet_bytes:P(repairRaw).bytes,packet_sha256:P(repairRaw).sha256,source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,review_blob:P(reviewRaw).git_blob,review_bytes:P(reviewRaw).bytes,review_sha256:P(reviewRaw).sha256,review_blobs:[P(reviewRaw).git_blob]};
 Object.assign(row,{source_bytes:P(source).bytes,source_sha256:P(source).sha256,audit_bytes:P(audit).bytes,audit_sha256:P(audit).sha256,source_origin:origin});
 const canonicalMetadata={...metadata,source_packet:P(repairRaw)};
 item.packet=P(repairRaw);item.source=P(source);item.audit=P(audit);item.canonical_row=row;item.metadata=P(J(canonicalMetadata));
 item.source_packet_body_pointers=[["files","source/ElevenFiveFourMirroredEightOneIncoming.lean"]];
 item.audit_packet_body_pointers=[["files","ImportedAudit.lean.txt"]];
 const reviewFile="targets/ElevenFiveFourMirroredEightOneIncoming/independent_source_review.json";
 item.reviews=[{file:reviewFile,pin:P(reviewRaw),status_pointer:["status"],expected_status:"PASS_INDEPENDENT_R1_DELTA_API_NATIVE_PENDING",identity_fields:{reviewer:"/root/support_witness_lean",source_author:"/root"},checks_pointer:["checks"],findings_pointer:["findings"],declared_check_count:review.check_count,declared_finding_count:review.finding_count,checks_format:{kind:"passing_check_name_strings"},source_pin_pointers:[["source","sha256"]],audit_pin_pointers:[["audit","sha256"]]}];
 set(item.source_file,source,"EightOne R1 exact current source");
 if(files[item.audit_file]!==audit)throw Error("Unchanged audit differs");
 set(item.packet_file,repairRaw,"EightOne R1 actual Root repair packet");
 set(item.metadata_file,J(canonicalMetadata),"Current derived canonical metadata including actual repair packet");
 set(reviewFile,reviewRaw,"Actual independent current-source delta/full-audit review");
 set("targets/ElevenFiveFourMirroredEightOneIncoming/AUTHOR_CURRENT_ENDPOINTS.json",B(repair.files["CURRENT_ENDPOINTS.json"]),"Exact source-author current metadata preserved");
 authority.schema="p196-r91-physical-four-suffix-three-source-authorities-v1";
 authority.module_order=authority.module_order.slice(1);authority.endpoint_counts=[2,2,2];authority.modules=[item,...authority.modules.slice(2)];
 set("SOURCE_AUTHORITIES.json",J(authority),"Three active exact current source authorities; prior four preserved");
 const revisedRows=[row,...input.modules.slice(2)];
 const revisedOrigins=Object.fromEntries(revisedRows.map(row=>[row.module,row.source_origin]));
 const revisedInput={...input,schema:"p196-r91-physical-four-suffix-three-input-v1",status:"PENDING_ACTUAL_ROOT_ACCEPTED_MIRROREDNEXT_PREFIX",modules:revisedRows,source_origins:revisedOrigins,source_authorities:{spec_file:"SOURCE_AUTHORITIES.json",spec:P(J(authority))},accepted_prefix:null,scope:{new_module_count:3,new_endpoint_count:6,new_native_processes:9,old_module_count:4,old_native_processes:0,project_import_closure_count:7}};
 set("input.pending.json",J(revisedInput),"Suffix-three input pending genuine prefix admission");
 const path="source_authority_binding.py";
 for(const [before,after,label]of[
  ["Validate four frozen source packets and their complete independent review chains.","Validate three frozen suffix source packets and their complete independent review chains.","source adapter description"],
  ["The four current expanded audit layouts are fixed","The three current expanded audit layouts are fixed","three audit layouts"],
  ["p196-r91-physical-four-source-authorities-v1","p196-r91-physical-four-suffix-three-source-authorities-v1","source authority schema"],
  ['len(rows) == len(spec["modules"]) == 4','len(rows) == len(spec["modules"]) == 3',"three current modules"],
  ['spec["endpoint_counts"] == [2, 2, 2, 2]','spec["endpoint_counts"] == [2, 2, 2]',"three full2 counts"],
  ["Exact four/full8 source inventory required","Exact three/full6 source inventory required","source scope message"],
  ["len(endpoints) == len(set(endpoints)) == 8 and len(distinct_reviews) == 4","len(endpoints) == len(set(endpoints)) == 6 and len(distinct_reviews) == 3","six endpoints and three active reviews"],
  ["Exact eight distinct full endpoints and four review records required","Exact six distinct full endpoints and three review records required","distinct review message"],
  ["p196-r91-four-current-source-review-bindings-v1","p196-r91-physical-four-suffix-three-source-review-bindings-v1","source receipt schema"],
  ["ALL_4_CURRENT_SOURCES_8_FULL_AUDITS_AND_4_REVIEW_RECORDS_VALIDATED_NO_NATIVE","ALL_3_CURRENT_SOURCES_6_FULL_AUDITS_AND_3_REVIEW_RECORDS_VALIDATED_NO_NATIVE","source receipt status"],
  ['"module_count": 4, "full_endpoint_count": 8','"module_count": 3, "full_endpoint_count": 6',"source receipt counts"],
  ['"independent_review_record_count": 4','"independent_review_record_count": 3',"source receipt review count"]
 ])replace(path,before,after,label);
 return {files,recipes,authority,input:revisedInput,originalInput:input,moduleOrder:revisedRows.map(r=>r.module),baseOldOrder:base.old_module_order,prefixOrder:[base.module_order[0]],oldOrder:[...base.old_module_order,base.module_order[0]],scope:revisedInput.scope};
}
