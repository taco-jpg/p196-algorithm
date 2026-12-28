(function deriveUpperTailSource02Evidence(I,H,G){
const clone=v=>JSON.parse(JSON.stringify(v)), same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const obj=k=>JSON.parse(I.documents[k].text), pin=k=>I.documents[k].pin;
for(const [key,item] of Object.entries(I.documents))if(!same(G.textPin(item.text),item.pin))throw Error("Document identity "+key);
const old=obj("old_api"), current=obj("repair_api"), source=I.documents.source.text, peer=obj("peer"), adoption=obj("adoption");
if(!same(peer.current,pin("source"))||!same(adoption.source,pin("source"))||peer.summary.independent_passed!==319||adoption.independent_peer_passed!==319)throw Error("Current review");
const api=clone(old);
api.schema="p196.e8-upper-tail-ten-source02-complete-preparation-api.v1";
api.source=pin("source");
api.parser="Exact current ROOT169 repair API declaration boundaries plus the two byte-identical inherited macros; headers end at :=. Supplier metadata is inherited byte-for-byte from the closed original API.";
api.own_declarations=old.own_declarations.filter(x=>x.kind==="macro").map(clone);
for(const item of api.own_declarations)if(source.slice(item.start_utf16,item.end_utf16)!==item.text)throw Error("Macro changed");
for(const d of current.declarations){
 const header=d.header+":=";
 if(source.slice(d.start,d.end)!==d.full||!d.full.startsWith(header))throw Error("Current declaration "+d.name);
 api.own_declarations.push({name:d.name,kind:"theorem",private:d.private,start_utf16:d.start,end_utf16:d.end,
 header_start_utf16:d.start,header_end_utf16:d.start+header.length,text:d.full,header,
 complete_body_computed_pin:G.textPin(d.full),complete_header_computed_pin:G.textPin(header)});
}
api.own_declarations.sort((a,b)=>a.start_utf16-b.start_utf16);
if(api.own_declarations.length!==9)throw Error("Declaration count");
const attachment=api.actual_sixth_attachment_reuse;
const at=source.indexOf(attachment.after);
if(at<0||source.indexOf(attachment.after,at+1)>=0)throw Error("Actual attachment");
attachment.target=pin("source");attachment.target_start_utf16=at;attachment.target_end_utf16=at+attachment.after.length;
api.source02_repair={root_API:pin("repair_api"),inverse:pin("inverse"),root_packet:pin("root_packet"),
 current_peer:pin("peer"),root_adoption:pin("adoption"),original_failure:pin("failure"),
 prior_source_API:pin("old_api"),prior_source_peer:pin("old_peer"),preserved_old_headers:8,
 preserved_public_types:2,preserved_old_private_proofs:4,new_private_helper:"refined_early_rows",
 same_complete_supplier_spans:93,same_private_aliases:25,performance_measured:false,OOM_location:null};
const deps=clone(obj("old_dependencies"));deps.source=pin("source");
deps.source02_repair={baseline_source:old.source,current_source:pin("source"),inverse:pin("inverse"),
 peer:pin("peer"),adoption:pin("adoption"),all_record_bodies_imports_and_DFS_order_unchanged:true};
const docs={};for(const k of ["root_packet","repair_api","inverse","adoption","core_checks","API_checks","physical_checks","old_api","old_peer","peer_manifest","peer_handoff","failure"])docs[k]=clone(I.documents[k]);
const capsule={schema:"p196.e8-upper-tail-source02-exact-review-evidence-capsule.v1",
 status:"EXACT_319_REPAIR_CHECKS_AND_ROOT_ADOPTION_SOURCE_ONLY_UNCOMPILED",
 source:pin("source"),peer:pin("peer"),documents:docs,independent_checks:319,
 check_counts:{core_checks:128,API_checks:104,physical_checks:87},prior_checks_reused_not_recounted:3319,
 compiler_calls:0,accepted_proof_replay:0,original_requests:0,opaque_body_reads:0,LOCAL_GET:0,refs:0,runtime:0};
const artifacts={};function put(k,v){const text=JSON.stringify(v,null,2)+"\n";artifacts[k]={text,pin:G.textPin(text),value:v};}
put("source_api",api);put("source_dependencies",deps);put("source_checks",capsule);
const packet={schema:"p196.e8-upper-tail-source02-preparation-source-binding.v1",
 status:"EXACT_ROOT_ADOPTED_SOURCE_REPAIR_UNCOMPILED",selected_module:api.module,selected_source:pin("source"),
 source_api:artifacts.source_api.pin,dependencies:artifacts.source_dependencies.pin,
 current_source_peer:pin("peer"),review_evidence:artifacts.source_checks.pin,source_peer_custody:pin("peer_custody"),
 source_peer_manifest:pin("peer_manifest"),source_peer_handoff:pin("peer_handoff"),root_adoption:pin("adoption"),
 root_source_packet:pin("root_packet"),root_repair_API:pin("repair_api"),inverse:pin("inverse"),
 source_candidate:clone(adoption.subject),complete_own_declarations:9,complete_supplier_spans:93,private_aliases:25,
 public_endpoints:clone(api.public_endpoint_names),accepted105_unchanged:true,original_failure:pin("failure"),
 OOM_location:null,performance_measured:false,actual_source_freeze:null,native_result:null,
 actions:{Lean_compile:false,accepted_recompile:false,accepted_replay:false,runtime:false,original_acquisition:false,
 opaque_body_read:false,LOCAL_body_get:false,refs:false}};
put("source_packet",packet);
const target=clone(I.baseline_target);Object.assign(target,pin("source"),{path:I.source_path});
for(const it of target.intended_types){
 const d=api.own_declarations.find(x=>x.name===it.name);
 if(d.header!==it.source_header||peer.exact_public_headers.find(x=>x.name===it.name).header+":="!==d.header)throw Error("Public header");
 it.start_utf16=d.start_utf16;it.type_end_utf16=d.header_end_utf16-3;
 it.complete_header_computed_pin=d.complete_header_computed_pin;
}
return{artifacts,target};
})