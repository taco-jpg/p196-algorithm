function checkFoundationFull93OptionalOuterSource(I,U){
 const checks=[];const req=(v,m)=>{if(!v)throw Error("Full93 optional outer source: "+m);checks.push({check:m,pass:true});};
 const eq=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const pin=r=>({bytes:r.bytes===undefined?r.size:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const ident=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 req(I.schema==="p196-foundation-full93-actual-optional-runtime-source-input-v1","Exact focused source input");
 req(I.pool&&typeof I.pool==="object","Complete source body pool");
 for(const [k,v]of Object.entries(I.pool)){
  req(typeof v.body==="string","Complete body "+k);
  U.assertIdentity(ident(v.body),pin(v.record),"Source pool "+k);
  req(pin(v.record).computed_git_blob===k,"Exact whole byte identity "+k);
 }
 const get=k=>{req(!!I.pool[k],"Retained source reference "+k);return I.pool[k];};
 const obj=k=>JSON.parse(get(k).body);
 const S=I.selected,B=I.before,P=I.producer;
 const fixed={native:"700a3565e532a00d2466a35fed6d2b1cc6043810",native_template:"7640f08e03f68b57db9dc355da3e56042412a59a",binding_decoder:"99f6cc9474da1d3d281b824473691db15113f241",native_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"};
 for(const[k,v]of Object.entries(fixed))req(S[k]===v,"Unchanged selected "+k);
 const currentPins={host:"cfbc63a518653e48bbf821b7dc3126f77f897110",host_template:"58ac3eca94de67b845b140fcc16102385d0715c2",contract:"29f93cc42c3dc6e2319f5b759ce136de156e0e53",recipe:"6bea9f473dc2569da85d0c46b13a13ccac1415cf"};
 for(const[k,v]of Object.entries(currentPins))req(S[k]===v,"Exact new outer "+k);
 req(B.index==="fdcd184aae301137afe17245b4c5e7f17473a453","Complete historical fdcd index preserved");
 const oldIndex=obj(B.index),oldChecks=obj(I.history.old411_checks);
 req(oldChecks.check_count===411&&oldChecks.pass_count===411&&oldChecks.failed.length===0,"Retained original411 result only");
 req(I.history.reruns===0&&I.operations.old411_reruns===0,"No original411 rerun");
 req(I.history.old_full_inverse.computed_git_blob==="810db3ee055e01ada683ddddb89ee4576866d854","Original complete source inverse remains separately pinned");
 const inv=obj(I.inverse);
 req(inv.pair_count===4&&inv.stage_count===16&&inv.pairs.length===4,"Complete four-pair sixteen-stage outer-only inverse");
 req(inv.before_index.computed_git_blob===B.index,"Inverse begins at exact fdcd packet");
 let stages=0;
 for(const p of inv.pairs){
  const b=inv.pool[p.before.body_ref],a=inv.pool[p.after.body_ref];
  req(b&&a&&b.body!==a.body,"Whole distinct before/after "+p.path);
  U.assertIdentity(ident(b.body),pin(p.before.record),"Before "+p.path);
  U.assertIdentity(ident(a.body),pin(p.after.record),"After "+p.path);
  eq(b.record,p.before.record,"Before pool record "+p.path);eq(a.record,p.after.record,"After pool record "+p.path);
  let forward=b.body;
  for(const s of p.stages){req(Number.isSafeInteger(s.start)&&s.start>=0&&forward.slice(s.start,s.start+s.before.length)===s.before,"Exact forward span "+p.path+" "+stages);forward=forward.slice(0,s.start)+s.after+forward.slice(s.start+s.before.length);stages++;}
  req(forward===a.body,"Complete forward body "+p.path);
  let reverse=a.body;
  for(const s of p.stages.slice().reverse()){req(reverse.slice(s.start,s.start+s.after.length)===s.after,"Exact reverse span "+p.path+" "+s.start);reverse=reverse.slice(0,s.start)+s.before+reverse.slice(s.start+s.after.length);}
  req(reverse===b.body,"Complete inverse body "+p.path);
 }
 req(stages===16,"All source positions accounted");
 const pathKey={"VerifyHostBoundary.js":"host","HostInput.template.json":"host_template","OutputContract.json":"contract","InputRecipe.md":"recipe"};
 for(const p of inv.pairs){const k=pathKey[p.path.split("/").pop()];req(k&&p.before.body_ref===B[k]&&p.after.body_ref===S[k],"Inverse selected path mapping "+p.path);}
 for(const[k,v]of Object.entries(inv.literal_selected)){const key={native:"native",native_template:"native_template",binding_decoder:"binding_decoder",native_decoder:"native_decoder",byte_utility:"utility"}[k];if(key)req(pin(v).computed_git_blob===S[key],"Inverse immutable "+k);}
 const producerPins={host:"a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b",spec:"8e25d5a4f9c4ef74991996335810eb7d13d9ac1e",workflow:"0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b",inactive:"58528e2b1a008740e442e599dafa96270b03a23f",selector:"4a9d240993ef0f8cf74e3f0fd02e961a1784b509",parent_root_custody:"dcf05cce5d5fdcc25d3860fbf0846473f6f0f77c",parent_peer_custody:"7bb07cccedcc7277dff66d252c0e781947a8929d"};
 for(const[k,v]of Object.entries(producerPins))req(P.selected[k]===v,"Exact reviewed producer "+k);
 req(P.peer_index==="483b7d9e291895223863d9201bffac1f3fb33462"&&P.peer_review==="4468b6085875eb8826b4595a4558b35e35973b49","Genuine391 producer peer pinned without rerun");
 req(obj(P.peer_review).status==="PASS_SOURCE_ONLY_BOUND_PARENT_AND_OPTIONAL_COMPANION_NO_RUNTIME_CORRECTION","Bound producer review has no runtime correction");
 const ps=obj(P.selected.spec),pb=obj(P.baseline.spec),pol=ps.runtime_companion;
 req(ps.source_files.length===12&&new Set(ps.source_files.map(x=>x.path)).size===12,"Twelve unique current runtime rows");
 eq(ps.source_files,pb.source_files.concat([pol.selected_source]),"One optional selector row after eleven literal sources");
 req(pol.selected_source.computed_git_blob===P.selected.selector,"Selected source policy hash");
 eq(ps.component,pb.component,"Literal native component all fields");eq(ps.counts,pb.counts,"Literal source/native custody counts");
 eq(ps.host_binding_export,pb.host_binding_export,"Binding export stays exact49+2 interface");
 req(ps.output_raw_contract.native_success_files===49&&ps.output_raw_contract.separate_host_binding_files===2,"Native49 and separate two binding originals");
 req(ps.output_raw_contract.whole_primary_only===false&&ps.output_raw_contract.optional_companion===true,"Two explicit packaging flags");
 const restored=JSON.parse(get(P.selected.spec).body);restored.state=pb.state;
 const dynamic=["source_commit","base_commit","run_id","job_id","attempt","artifact","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","outcome","native_attempt_record","native_acceptance_record"];
 for(const k of dynamic)restored.parent[k]=pb.parent[k];
 restored.parent.provider_archive_request_owner=pb.parent.provider_archive_request_owner;restored.source_files=pb.source_files;restored.output_raw_contract.whole_primary_only=pb.output_raw_contract.whole_primary_only;restored.output_raw_contract.optional_companion=pb.output_raw_contract.optional_companion;delete restored.runtime_companion;
 eq(restored,pb,"All remaining producer specification fields literal");
 req(ps.parent.source_commit==="e2a2bbb381ba150ca64b441eefa8aed5cd1a9325"&&ps.parent.run_id===52107789627&&ps.parent.job_id===161123498714&&ps.parent.attempt===1,"Genuine past369 execution only");
 req(ps.parent.artifact.id===17975892589&&ps.parent.artifact.bytes===9076245204,"Genuine past369 primary bound");
 req(ps.parent.native_admission_record===null&&ps.parent.outcome.terminal_conclusion==="success","No parent native object transfer");
 eq(pin(ps.parent.root_custody_review_record),pin(get(P.selected.parent_root_custody).record),"Whole Root past custody join");
 eq(pin(ps.parent.independent_custody_review_record),pin(get(P.selected.parent_peer_custody).record),"Whole independent past custody join");
 req(Object.values(ps.future).every(v=>v===null),"All prospective producer execution fields NULL");
 const pi=obj(P.inverse);
 for(const p of pi.pairs){let f=p.before?p.before.body:"";for(const s of p.stages){req(f.slice(s.start,s.start+s.before.length)===s.before,"Producer inverse span "+p.path+" "+s.start);f=f.slice(0,s.start)+s.after+f.slice(s.start+s.before.length);}req(f===p.after.body,"Whole selected producer delta "+p.path);}
 const native=get(S.native).body,nt=obj(S.native_template),oldContract=obj(B.contract),contract=obj(S.contract),ht=obj(S.host_template),oldHT=obj(B.host_template),h=get(S.host).body,oldH=get(B.host).body,selector=get(P.selected.selector).body,workflow=get(P.selected.workflow).body;
 for(const k of ["native_producer","scope","full_interfaces","native_raw"])eq(contract[k],oldContract[k],"Complete unchanged native contract "+k);
 for(const k of ["native","binding_decoder","native_decoder","byte_utility"])eq(contract.entries[k],oldContract.entries[k],"Literal selected native/decoder contract "+k);
 req(contract.entries.host.record.computed_git_blob===S.host&&contract.entries.host.template.computed_git_blob===S.host_template,"New host contract exact source and template");
 req(contract.host_producer.controller.computed_git_blob===P.selected.host&&contract.host_producer.spec.computed_git_blob===P.selected.spec&&contract.host_producer.selector.computed_git_blob===P.selected.selector,"New host producer pins");
 req(contract.host_producer.combined_producer_independent_review.computed_git_blob===P.peer_review,"Whole391 peer contract join");
 for(const k of ["baseline_host_source","baseline_host_spec","baseline_host_workflow","baseline_inactive_activation","component_scope","component_binding_template"])eq(ht[k],oldHT[k],"Literal template history/native source "+k);
 for(const[k,v]of Object.entries({host_source:"host",host_spec:"spec",host_workflow:"workflow",inactive_activation:"inactive",host_selector:"selector",parent_custody_review:"parent_root_custody",parent_custody_peer:"parent_peer_custody"}))eq(ht[k],get(P.selected[v]),"Template complete exact bound producer "+k);
 const future=["terminal_jobs","original_log","execution","runner_temp","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","artifacts_metadata","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
 eq(Object.keys(ht).filter(k=>ht[k]===null).sort(),future.slice().sort(),"Exactly fifteen future current host observation slots NULL");
 for(const k of future)req(ht[k]===null,"No fabricated current "+k);
 req(ht.source_verifier.computed_git_blob===S.host&&ht.source_entry==="verifyFoundationFull93ActualHostBoundary","Host template entry binding");
 req(ht.qualification.all_actual_and_fixture_invocations===0&&ht.qualification.optional_manifest_body_unheld===true,"No actual fixture or manifest body");
 req(contract.outer_route.current_execution===null&&contract.outer_route.current_log===null&&contract.outer_route.current_outputs===null,"Contract current originals unbound");
 req(contract.outer_route.genuine_successful369_parent.native_admission_record===null,"Past source authority is custody only");
 const section=(body,start,end)=>{const a=body.indexOf(start),b=body.indexOf(end,a);req(a>=0&&b>a,"Exact source preservation delimiters "+start);return body.slice(a,b);};
 req(section(h,"const jobs=text","const native=text")===section(oldH,"const jobs=text","const native=text"),"Whole current execution, activation and primary steps literal");
 req(section(h,"const native=text","const lines=I.original_log")===section(oldH,"const native=text","const lines=I.original_log"),"Whole native49 and two original bindings including three materialization fields literal");
 req(section(h,"const scope=text","req(spec.output_raw_contract")===section(oldH,"const scope=text","req(spec.output_raw_contract"),"Native scope, resource and context guards literal");
 req(h.includes("source.value.selected_files===17")&&!h.includes("source.value.selected_files===16"),"Actual preflight17 follows producer");
 const invariants=[
  'const SELECTED=','U.assertIdentity(norm(I.host_spec.record),SELECTED.spec',
  'code(I.host_selector,SELECTED.selector.computed_git_blob',
  'spec.source_files.length===12','policy.complete_regular_files===3',
  'policy.complete_byte_cap===1073741824','policy.selector_wall_seconds===180',
  'policy.selector_external_cleanup_seconds===3','policy.current_manifest_record===null',
  'const runtimeSelection=marker("FOUNDATION93_RUNTIME_COMPACT",false)',
  'arts.length>=1&&arts.length<=2','primaryRows.length===1&&runtimeRows.length<=1',
  'primaryRows.length+runtimeRows.length===arts.length','new Set(arts.map(a=>a.id)).size===arts.length',
  'a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit',
  'r.primary_artifact_id===primary.id','r.complete_artifact_regular_files===3',
  'r.native_acceptance===false','optionalManifestRecord.bytes<=1048576',
  'bindingRecord.bytes<=8388608','U.assertIdentity(bindingRecord,norm(c.binding_record)',
  'U.assertIdentity(norm(r.compact_record),norm(policy.compact_record)',
  'r.complete_uncompressed_bytes===optionalUncompressedBytes&&optionalUncompressedBytes<=policy.complete_byte_cap',
  'r.status==="OMITTED_NO_RUNTIME_COMPANION"','r.native_acceptance_changed===false',
  'r.partial_owned_directory_may_remain_unuploaded===true','Array.from(r.failure.message).length<=1000',
  'req(runtimeArtifact===null,"Omission marker has no uploaded runtime artifact")',
  'else req(runtimeArtifact===null,"No runtime artifact without its genuine complete selector marker")',
  'selectorStep.conclusion==="success"&&runtimeUploadStep.conclusion==="success"',
  'else req(runtimeUploadStep.conclusion!=="success"',
  'manifest_body_held:false','manifest_body_in_primary:false',
  'manifest_identity_is_selector_report_only:true','artifact_payload_acquired:false',
  'archive_payload_identity_authenticated:false','exact_member_bijection_verified_from_archive:false',
  'native_admission_affected:false','optional_companion:optionalCompanion',
  'current_output_archive_body_requests===0','current_output_archive_bodies_held===false',
  'output_zip_body_requests:0','native_admission:false'
 ];
 for(const q of invariants)req(h.includes(q),"Changed outer guard "+q);
 req(!h.includes('optional_companion:{selected:false,artifact:null,scope:"PRIMARY_ONLY_FROZEN_SOURCE"}'),"Retired primary-only claim removed");
 req(!h.includes('I.artifacts_metadata.total_count===1&&Array.isArray(arts)&&arts.length===1'),"Exactly-one-artifact assumption replaced");
 req(!h.includes("runtimeArtifact===null&&e.terminal_outcome"),"Optional absence is not a native outcome requirement");
 req(h.indexOf('const runtimeSelection=marker')>h.indexOf('const primary=primaryRows[0]'),"Companion evidence follows authenticated primary selection");
 const selectorNeed=['FOUNDATION93_RUNTIME_COMPACT','SELECTED_COMPLETE_RUNTIME_COMPANION','OMITTED_NO_RUNTIME_COMPANION','"primary_artifact_id"','"manifest_record"','"compact_record"','"primary_binding_record"','"complete_artifact_regular_files"','"complete_uncompressed_bytes"','"native_acceptance": False','"native_acceptance_changed": False'];
 for(const q of selectorNeed)req(selector.includes(q),"Literal producer marker field "+q);
 req(workflow.includes(P.selected.selector)&&workflow.endsWith(P.optional_workflow_suffix),"Exact selected selector workflow suffix");
 for(const q of ["continue-on-error: true","steps.primary.outcome == 'success'","steps.collect.outcome == 'success'","steps.runtime_compact.outputs.selected == 'true'","timeout --signal=TERM --kill-after=3s 180s","/retained/compact320.zip","/primary-artifact-bindings.original.json","/selection.json"])req(P.optional_workflow_suffix.includes(q),"Exact optional workflow boundary "+q);
 req(pol.current_artifact===null&&pol.current_manifest_record===null&&pol.current_selection===null,"All prospective optional identities NULL");
 req(pol.provider_requests===0&&pol.native_processes===0&&pol.new_mathematical_credit===0&&pol.native_scope_unchanged===true,"Selector has no new native scope or credit");
 req(contract.outer_route.optional_observation.manifest_body_reconstructed===false&&contract.outer_route.optional_observation.archive_member_bijection_claimed===false&&contract.outer_route.optional_observation.native_acceptance_affected===false,"Contract makes no absent manifest/archive/proof claim");
 req(get(S.recipe).body.includes("Do not synthesize selection.json")&&get(S.recipe).body.includes("Neither omission nor optional upload failure changes the native49+2 verdict"),"Genuine-only optional input recipe");
 for(const[k,v]of Object.entries(I.operations))req(v===0,"No prohibited execution "+k);
 for(const k of ["current_execution","current_originals","current_optional_manifest_body","current_optional_artifact","current_native_admission"])req(I[k]===null,"Source-only external "+k);
 req(I.author_involvement.native_component&&I.author_involvement.outer_host&&I.author_involvement.actual_control_base&&I.author_involvement.independent_review_required,"Explicit source authorship and independent-review obligation");
 Function(h+";return verifyFoundationFull93ActualHostBoundary;");
 req(true,"Changed JavaScript parsed without invoking actual function");
 return{schema:"p196-foundation-full93-optional-outer-source-checks-v1",status:"PASS_SOURCE_ONLY_BOUND369_OPTIONAL_RUNTIME_OUTER",checks,check_count:checks.length,pass_count:checks.length,failed:[],selected:I.selected,complete_inverse:I.inverse,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,native_processes:0,old411_reruns:0,current_archive_requests:0,qualification:"Only source byte identities, complete reversible changes, selected producer fields and NULL current templates were checked. No actual or synthetic full93 output was invoked."};
}
