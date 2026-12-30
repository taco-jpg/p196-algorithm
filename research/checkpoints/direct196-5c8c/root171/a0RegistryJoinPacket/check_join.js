"use strict";
return function run(I,H){
 const checks=[];
 const check=(name,ok,detail=null)=>checks.push({name,passed:!!ok,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const data={}; for(const [name,v] of Object.entries(I.bodies)){check("whole-body:"+name,same(H.pin(v.content),v.pin));data[name]=JSON.parse(v.content);}
 const {plan:P,registry:R,ledger:L,routes:T,intake:A,canonical:C,adoption:D}=data;
 check("core124",Object.keys(P.providers).length===124&&P.provider_count===124);
 check("registry1038",Array.isArray(R)&&R.length===1038&&new Set(R.map(x=>x.module)).size===1038);
 check("ledger710",L.count===710&&L.consumed_source_ids.length===710&&new Set(L.consumed_source_ids).size===710);
 check("canonical-registry-binding",samePin(C.accepted_registry_after,I.bodies.registry.pin));
 check("adoption-registry-binding",samePin(D.accepted_registry_after,I.bodies.registry.pin));
 check("canonical-ledger-binding",samePin(C.consumption_after,I.bodies.ledger.pin));
 check("adoption-ledger-binding",samePin(D.consumption_after,I.bodies.ledger.pin));
 check("selected-source-unconsumed",!L.consumed_source_ids.includes(A.source.git_blob));
 check("selected-source",A.source.git_blob==="3c9a58a9b06971dcd8228fa4a5c798704f44dbde");
 check("intake-core-plan",A.selected_plan.git_blob===I.bodies.plan.pin.git_blob);
 check("plan-route",P.routes.inventory.git_blob===I.bodies.routes.pin.git_blob);
 const rByModule=new Map(R.map(x=>[x.module,x]));
 const tByModule=new Map(T.rows.map(x=>[x.module,x]));
 const pinSame=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const contentSame=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256;
 const rows=[],intersection=[],missing=[],conflicts=[],sameSources=[],sameObjects=[];
 const kinds={},codecs={},qualifications={};
 for(const module of Object.keys(P.providers).sort()){
  const p=P.providers[module],t=tByModule.get(module),r=rByModule.get(module);
  check(module+":route-exists",!!t);
  if(!t)continue;
  check(module+":literal-provider-record",same(p,t.selected_record));
  check(module+":source-pin",pinSame(p.source,t.raw_source));
  check(module+":object-pin",pinSame(p.object,t.raw_object));
  check(module+":imports",same(p.imports,t.imports));
  check(module+":original-authority-retained",!!t.original_authority&&!!t.observed_member_receipt&&t.current_receiver_bytes_verified===false);
  const nameStatus=!r?"EXTERNAL_TO_ACCEPTED1038":
    pinSame(p.source,r.source)&&contentSame(p.object,r.object)&&same(p.imports,r.imports)?"EXACT_REGISTRY_PAIR":"MODULE_IDENTITY_CONFLICT";
  if(nameStatus==="EXACT_REGISTRY_PAIR")intersection.push(module);
  else if(nameStatus==="EXTERNAL_TO_ACCEPTED1038")missing.push(module);else conflicts.push(module);
  const sourceMatches=R.filter(x=>contentSame(x.source,p.source)).map(x=>x.module);
  const objectMatches=R.filter(x=>contentSame(x.object,p.object)).map(x=>x.module);
  if(sourceMatches.length)sameSources.push({module,registry_modules:sourceMatches});
  if(objectMatches.length)sameObjects.push({module,registry_modules:objectMatches});
  const kind=t.object_transport.kind,codec=t.object_transport.codec||kind;
  kinds[kind]=(kinds[kind]||0)+1;codecs[codec]=(codecs[codec]||0)+1;
  const qual=t.original_authority.classification||t.original_authority.qualification||t.original_authority.kind;
  qualifications[qual]=(qualifications[qual]||0)+1;
  rows.push({module,status:nameStatus,original_provider:p,complete_original_transport_row:t,registry_match:r||null,same_source_content_modules:sourceMatches,same_object_content_modules:objectMatches});
 }
 const reverseDifference=R.filter(x=>!P.providers[x.module]).map(x=>x.module);
 check("zero-name-and-content-intersection",intersection.length===0&&conflicts.length===0&&sameSources.length===0&&sameObjects.length===0);
 check("external124",missing.length===124&&rows.length===124);
 check("registry-minus-core1038",reverseDifference.length===1038);
 check("transport-counts",kinds.actions_artifact_member===84&&kinds.historical_encoded_object===38&&kinds.accepted_zip_member===2);
 check("selected-minimal-context",P.node_count===125&&P.project_import_edges===193&&P.target_count===1&&Object.keys(P.pending_providers).length===0);
 const subset={schema:"P196_A0_CORE124_EXTERNAL_TRANSPORT_V1",status:"ALL124_EXTERNAL_ORIGINAL_QUALIFICATIONS_RETAINED_CURRENT_BYTES_NOT_ACQUIRED",basis:{core_plan:I.bodies.plan.pin,registry:I.bodies.registry.pin,consumed_ledger:I.bodies.ledger.pin,transport:I.bodies.routes.pin},target:A,rows,topological_order:P.topological_order,transport_categories:kinds,codec_counts:codecs,original_qualification_counts:qualifications,archives:T.archives,physical_git_inputs:T.physical_git_inputs,authority_policy:T.authority_policy,
  receiver_policy:{registry_mutation:false,source_reservation:false,provider_compilation:false,provider_replay:false,current_receiver_bytes_verified:false,raw_binary_or_archive_acquired_here:false,original_B3410_entrypoint_is_not_a_selected_a0_config:true}};
 return {schema:"P196_A0_CORE124_ACCEPTED1038_JOIN_RESULT_V1",status:checks.every(x=>x.passed)?"PASS_LITERAL_METADATA_JOIN":"FAIL",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,summary:{selected_providers:124,accepted_registry:1038,consumed_ledger:710,exact_pair_intersection:intersection.length,module_name_conflicts:conflicts.length,same_source_bytes_different_module:sameSources.length,same_object_bytes_different_module:sameObjects.length,external_provider_count:missing.length,registry_not_required_count:reverseDifference.length,core_source_consumed:L.consumed_source_ids.includes(A.source.git_blob),provider_source_bytes:rows.reduce((s,x)=>s+x.original_provider.source.bytes,0),provider_object_bytes:rows.reduce((s,x)=>s+x.original_provider.object.bytes,0),transport_categories:kinds,codec_counts:codecs,original_qualification_counts:qualifications},intersection,external_modules:missing,registry_not_required_modules:reverseDifference,conflicts,sameSources,sameObjects,subset};
};