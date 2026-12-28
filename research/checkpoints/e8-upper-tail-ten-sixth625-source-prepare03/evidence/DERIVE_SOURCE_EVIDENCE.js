(function buildSource03Evidence(I,H,G){
const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
for(const [name,item]of Object.entries(I.documents)){
 if(!same(G.textPin(item.text),item.pin))throw Error("Exact embedded document: "+name);
}
const root=JSON.parse(I.documents.root_adoption.text),peer=JSON.parse(I.peer.text),api=JSON.parse(I.api.text),checks=JSON.parse(I.documents.full_peer_checks.text),custody=JSON.parse(I.custody.text),author=JSON.parse(I.documents.author_packet.text);
for(const item of [I.source,I.peer,I.api,I.dependencies,I.custody])if(!same(G.textPin(item.text),item.pin))throw Error("Full input identity");
if(!same(root.source,I.source.pin)||!same(root.API,I.api.pin)||!same(root.dependencies,I.dependencies.pin)||!same(root.peer_report,I.peer.pin)||!same(root.peer_custody,I.custody.pin)||root.passed!==14||root.failed!==0||root.first_preparation_branch!==I.names.branch)throw Error("Final root authority");
if(peer.counts.independent_passed!==3021||checks.passed!==3021||checks.failed!==0||checks.rows.length!==3021||checks.rows.some(x=>x.status!=="PASS")||custody.independent_passed!==3021||!custody.all_primary_bodies_fully_read_back)throw Error("Complete source peer authority");
if(!same(peer.public_types,api.public_types)||!same(root.public_types,api.public_types)||Object.values(author.current_actuals).some(x=>x!==null))throw Error("Source-only public contract");
const capsule={schema:"p196.e8-upper-tail-source03-exact-review-evidence-capsule.v1",status:"EXACT_3021_GENUINE_CHECKS_AND_14_ROOT_BINDINGS_SOURCE_ONLY_UNCOMPILED",
 source:I.source.pin,peer:I.peer.pin,independent_checks:3021,root_binding_checks:14,documents:I.documents,
 author_reproduction_separate:{static:1219,local_scalar:41},
 original_author_packet_preserved:true,performance_measured:false,
 compiler_calls:0,accepted_proof_replay:0,original_requests:0,opaque_body_reads:0,LOCAL_GET:0,refs:0,runtime:0};
const capsuleText=JSON.stringify(capsule,null,2)+"\n",capsulePin=G.textPin(capsuleText);
const packet={schema:"p196.e8-upper-tail-source03-preparation-source-binding.v1",status:"EXACT_ROOT_ADOPTED_SOURCE_REPAIR_UNCOMPILED",
 selected_module:I.names.module,selected_source:I.source.pin,source_api:I.api.pin,dependencies:I.dependencies.pin,
 current_source_peer:I.peer.pin,full_source_peer_checks:I.documents.full_peer_checks.pin,review_evidence:capsulePin,
 source_peer_custody:I.custody.pin,source_peer_manifest:I.documents.peer_manifest.pin,source_peer_handoff:I.documents.peer_handoff.pin,
 root_adoption:I.documents.root_adoption.pin,root_source_packet:I.documents.author_packet.pin,source_inverse:I.documents.source_inverse.pin,
 source_candidate:peer.subject,complete_own_declarations:11,complete_supplier_files:16,complete_supplier_spans:93,private_aliases:25,
 public_endpoints:api.public_endpoint_names,public_types:api.public_types,accepted105_unchanged:true,accepted_input:root.accepted_input,
 first_preparation_branch:I.names.branch,original_author_actuals_unchanged:author.current_actuals,
 legacy_custody_key_qualification:"source_author_custody is the retained runtime key for the complete current genuine peer custody; the independent author custody remains separately bound by the root adoption.",
 actual_source_freeze:null,native_result:null,performance_measured:false,OOM_location:null,
 actions:{Lean_compile:false,accepted_recompile:false,accepted_replay:false,runtime:false,original_acquisition:false,opaque_body_read:false,LOCAL_body_get:false,refs:false}};
const target=JSON.parse(JSON.stringify(I.baseline_target));Object.assign(target,I.source.pin,{path:author.source_path});
target.intended_types=target.intended_types.map((old,i)=>{
 const type=api.public_types[i],declaration=api.own_declarations.find(x=>x.name===old.name);
 if(type.name!==old.endpoint||type.header!==old.source_header||!declaration||I.source.text.slice(declaration.start_utf16,declaration.header_end_utf16)!==type.header)throw Error("Current public declaration attachment");
 return{...old,start_utf16:declaration.start_utf16,type_end_utf16:declaration.start_utf16+type.type_declaration.length};
});
return{capsule:{value:capsule,text:capsuleText,pin:capsulePin},packet:{value:packet,text:JSON.stringify(packet,null,2)+"\n",pin:G.textPin(JSON.stringify(packet,null,2)+"\n")},target};
})