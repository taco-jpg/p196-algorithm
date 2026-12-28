function verifyCustody(input,G){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 const {manifest,custody,handoff,qualification,author,readbacks,physical}=input;
 const byPath=new Map(physical.map(f=>[f.path,f]));c("physical paths unique",byPath.size===71);
 for(const r of readbacks){c("full Git identity "+r.role,r.actual.git_blob===r.expected.git_blob);c("full SHA256 "+r.role,r.actual.sha256===r.expected.sha256);c("complete byte length "+r.role,r.actual.bytes===r.expected.bytes);c("physical author path "+r.role,byPath.get(r.path)?.sha===r.actual.git_blob);}
 c("exact primary count",readbacks.length===68&&manifest.payload_count===68&&custody.payload_count===68);
 c("exact primary byte total",readbacks.reduce((a,r)=>a+r.actual.bytes,0)===5060232&&manifest.total_payload_bytes===5060232&&custody.total_payload_bytes===5060232);
 c("manifest unique paths",new Set(manifest.payloads.map(x=>x.path)).size===68);
 c("manifest unique roles",new Set(manifest.payloads.map(x=>x.role)).size===68);
 for(const f of handoff.files)c("complete handoff physical file "+f.path,byPath.get(f.path)?.sha===f.pin.git_blob);
 for(const [label,o]of [["manifest",manifest],["custody",custody],["handoff",handoff],["author",author]]){c(label+" exact candidate",o.candidate==="50e6e68baf0834b729b74835dc96ab953384951d");c(label+" exact tree",o.tree==="ea06eed411d270f9ec0505095802666f6505ac6b");c(label+" exact packet",o.packet.git_blob==="146a328f852823fdad4780a4c1bf2ee883f36b2d");}
 for(const key of ["source","residual","API","dependencies","required102","author","whole","manifest","readbacks","current_provider_authority","current_metadata_erratum"]){const p=custody[key];c("complete custody pin "+key,input.pins.some(x=>same(x,p)));}
 c("corrected required102 qualification",same(qualification.base.accepted_required,custody.required102));
 c("current source qualification",same(qualification.base.source,custody.source));
 c("root Heads review bound",same(qualification.base.heads.current_source_review,input.headsReviewPin));
 c("current Heads exact source",qualification.base.heads.source.git_blob==="19570301254e984b5bdf301bf53a390ac87f107a");
 c("frozen historical metadata preserved",qualification.frozen_packet_and_API_preserved===true&&qualification.exact_sources_unchanged===true);
 c("base native acceptance absent",qualification.base.native_acceptance===null&&custody.native_acceptance===null);
 c("actual source freeze absent",custody.actual_source_freeze===null);
 c("no residual runtime map",qualification.separate_residual.common_derived_runtime_map===null&&qualification.separate_residual.union_created===false);
 c("all old payloads retained",custody.all_historical_payloads_retained===true);
 c("zero source/API changes",custody.source_byte_changes===0&&custody.API_byte_changes===0);
 c("no original/runtime/ref activity",custody.original_requests===0&&custody.opaque_reads===0&&custody.LOCAL_remote_GETs===0&&custody.ref_writes===0&&custody.runtime_invocations===0);
 c("no accepted proof execution",custody.accepted_input_recompile===false&&custody.accepted_input_replay===false);
 return{schema:"p196.two18.independent-full-author-custody-checks.v1",status:"PASS",pass_count:checks.length,fail_count:0,full_primary_payloads:68,full_primary_bytes:5060232,physical_files:71,checks,readbacks};
}