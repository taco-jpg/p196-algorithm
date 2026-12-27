function buildCore1ProjectionAndRestoration() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[],ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
 const ba=load("semantic_core1_baseline"),ca=load("semantic_core1_contract"),ra=load("semantic_core1_readiness"),aa=load("semantic_core1_recent_api"),ha=load("semantic_core1_history"),sa=load("semantic_core1_source");
 const b=ba.value,c=ca.value,r=ra.value,a=aa.value,h=ha.value;
 ck("contract.baseline",eq(c.baseline_restoration,ba.pin));
 ck("contract.readiness",eq(c.readiness,ra.pin));
 ck("contract.api",eq(c.recent_originals_api,aa.pin));
 ck("contract.history",eq(c.subject_history,ha.pin));
 ck("scope.exact",eq([c.scope.subjects,c.scope.original_dependencies,c.scope.accepted191_dependencies,c.scope.other_original_dependencies,c.scope.total_modules,c.scope.new_source_axiom_commands],[1,55,50,5,56,3]));
 ck("source.exact",eq(H.pin(sa.text),c.subjects[0].source));
 ck("source.peer_exact",eq(c.source_peer,load("semantic_core1_source_peer").pin));
 const sourceImports=[...sa.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),namespace=sa.text.match(/^namespace (\S+)/m)?.[1],printed=[...sa.text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 ck("source.imports",eq(sourceImports,c.subjects[0].imports)&&eq(sourceImports,r.imports));
 ck("source.namespace",namespace===c.subjects[0].namespace&&namespace===r.namespace);
 ck("source.physical_module",c.subjects[0].module===r.module&&c.subjects[0].module!==namespace);
 ck("source.print_names",eq(printed,r.prints)&&eq(printed.map(n=>namespace+"."+n),c.subjects[0].axiom_commands)&&eq(c.subjects[0].printed_declarations,c.subjects[0].axiom_commands));
 ck("source.status",c.subjects[0].prior_status==="NOT_INVOKED"&&c.subjects[0].verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION");
 ck("source.uninvoked_history",h.subjects.length===1&&h.subjects[0].new_source_invoked===false&&h.subjects[0].original_failure_claimed===false);
 const oldFoundation=new Map(b.foundation_bundle.selected.map(x=>[x.module,x])),oldOther=new Map(b.original_objects.map(x=>[x.module,x])),readyRows=new Map(r.originals.map(x=>[x.module,x.row]));
 ck("foundation50",c.foundation_selected.length===50);
 ck("other5",c.original_objects.length===5);
 for(const row of c.foundation_selected){
  ck("foundation.byte_for_value."+row.module,eq(row,oldFoundation.get(row.module)));
  ck("foundation.readiness."+row.module,eq(row,readyRows.get(row.module)));
  ck("foundation.import_list."+row.module,eq(c.imports[row.module],b.imports[row.module]));
 }
 for(const row of c.original_objects){
  ck("other.byte_for_value."+row.module,eq(row,oldOther.get(row.module)));
  ck("other.readiness."+row.module,eq(row,readyRows.get(row.module)));
  ck("other.import_list."+row.module,eq(c.imports[row.module],b.imports[row.module]));
 }
 const originals=[...c.foundation_selected,...c.original_objects],originalSet=new Set(originals.map(x=>x.module)),subjectSet=new Set(c.subjects.map(x=>x.module));
 ck("all55.unique",originalSet.size===55);
 ck("subject.original_disjoint",c.subjects.every(s=>!originalSet.has(s.module)));
 ck("subject.native19_disjoint",c.subjects.every(s=>!b.subjects.some(t=>t.module===s.module)));
 ck("graph56",Object.keys(c.imports).length===56);
 ck("graph.readiness_exact",eq(c.imports,r.import_graph));
 const external=[...new Set(Object.values(c.imports).flat())].filter(m=>!Object.hasOwn(c.imports,m)).sort();
 ck("graph.external_exact",eq(external,[...b.external].sort()));
 const seen=new Set(),active=new Set(),topo=[];
 function visit(m){
  if(seen.has(m)||external.includes(m))return;
  ck("graph.bound_node."+m,Object.hasOwn(c.imports,m));
  ck("graph.acyclic."+m,!active.has(m));active.add(m);
  for(const dep of c.imports[m])visit(dep);
  active.delete(m);seen.add(m);topo.push(m);
 }
 visit(c.subjects[0].module);
 ck("graph.exact_reachable56",seen.size===56);
 ck("graph.originals_exact",originals.every(x=>seen.has(x.module)));
 ck("recent.only_two",eq(a.selected_modules,["P196.W20ScalarT240.ActualPackedCarryGates","P196.W20ScalarT240.PersistentThirdColumnSupport"]));
 ck("recent.contract_selector",eq(c.selected_recent_modules,a.selected_modules));
 ck("recent.current_original_rows",a.original_objects.length===2&&a.original_objects.every(x=>eq(x,c.original_objects.find(y=>y.module===x.module))));
 ck("recent.batch_modules",eq(a.batches.native33.modules,a.selected_modules)&&Object.keys(a.batches).length===1);
 ck("recent.metadata10",Object.keys(a.metadata_bindings).length===10&&eq(a.metadata_bindings,c.metadata_bindings));
 for(const [filename,pin]of Object.entries(a.metadata_bindings)){
  const blob=load("semantic_core1_metadata_"+filename);
  ck("metadata.whole_pin."+filename,eq(blob.pin,pin)&&eq(H.pin(blob.text),pin));
 }
 const result=load("semantic_core1_metadata_RECENT_NATIVE33_RESULT.json").value;
 const currentNative33=result.subjects||result.source_results||result.results;
 ck("native33.global_metadata_preserved",a.prior_native33_complete_history.original_subjects===33&&a.prior_native33_complete_history.successful===14&&a.prior_native33_complete_history.failed===6&&a.prior_native33_complete_history.blocked===13&&a.prior_native33_complete_history.complete_original_dependency_count===153);
 for(const row of a.original_objects){
  ck("native33.returncode."+row.module,row.original_execution.returncode===0);
  ck("native33.pending_raw."+row.module,row.raw_verification_completed===false&&row.bounded_gzip_and_raw_verification_required===true&&row.raw_decode_status==="PENDING_REQUIRED_BEFORE_THIS_INSTALLATION");
  ck("native33.no_recompile."+row.module,row.new_compile_requested===false&&row.proof_replay_requested===false);
  ck("native33.result_bound."+row.module,eq(row.original_result,a.metadata_bindings["RECENT_NATIVE33_RESULT.json"]));
 }
 ck("selectors.empty_official",eq(c.selected_official_modules,[]));
 ck("selectors.empty_std2",eq(c.selected_std2_modules,[]));
 ck("limits.exact",eq(c.limits,b.limits));
 ck("source_checkpoint.base_only",c.source_checkpoint.role==="BASE_ONLY"&&c.source_checkpoint.commit==="c07b1e33ed6fcb543f3af6f0a4ea6f75c2ebbcbb");
 ck("fixtures36",c.required_synthetic_cases===36);
 const projection={
  schema:"p196-code1-head-core-source-import-print-projection-v1",status:"METADATA_ONLY_ONE_SOURCE_NOT_INVOKED",
  repository:c.repository,contract:ca.pin,readiness:ra.pin,source_checkpoint:clone(c.source_checkpoint),
  scope:clone(c.scope),subjects:clone(c.subjects),imports:clone(c.imports),external,build_order:c.subjects.map(s=>s.module),original_topological_order:topo.filter(m=>originalSet.has(m)),
  originals:originals.map(row=>({module:row.module,kind:oldFoundation.has(row.module)?"FOUNDATION_ORIGINAL":"OTHER_ORIGINAL",row:clone(row)})),
  source_peer:c.source_peer,source_peer_handoff:load("semantic_core1_source_peer_handoff").pin,source_peer_index:load("semantic_core1_source_peer_index").pin,
  qualified_forward_original:clone(b.qualified_forward_original),selected_recent_modules:clone(a.selected_modules),recent_originals_api:aa.pin,subject_history:ha.pin,
  counts:{subjects:1,originals:55,foundation:50,other:5,graph_nodes:56,prints:3,synthetic_cases:36},
  qualifications:{canonical_acceptance:false,ledger_adoption:false,raw_identity_verification_required_before_install:true,native33_complete_history:a.prior_native33_complete_history,no_native19_or13_scope_change:true,no_mathematical_source_review_repeated:true},
  source_evaluations:0,compiler_invocations:0,original_payload_actions:0
 };
 const projectionText=JSON.stringify(projection,null,2)+"\n",projectionPin=H.pin(projectionText);
 const n=clone(b);
 n.schema=c.restoration_schema;n.status=c.restoration_status;n.ready=false;n.repository=c.repository;
 n.source_checkpoint=c.source_checkpoint.commit;n.source_checkpoint_role="BASE_ONLY";
 n.source_checkpoint_note="CP191 is the fixed base only. The one current source and exact current metadata must be staged separately; source presence at the base is not assumed.";
 n.source_checkpoint_provenance={base_checkpoint:c.source_checkpoint.commit,base_tree:c.source_checkpoint.tree,role:"BASE_ONLY",source_presence_at_base:"NOT_ASSUMED",authority:ca.pin,separately_pinned_sources:c.subjects.map(s=>({module:s.module,source:s.source})),separately_pinned_source_reviews:[c.source_peer],retained_prior_base_provenance:clone(b.source_checkpoint_provenance)};
 n.baseline_restoration=ba.pin;
 n.source_packet={source_import_print_projection:projectionPin,runtime_contract:ca.pin,readiness:ra.pin,source_peer:c.source_peer,source_peer_handoff:load("semantic_core1_source_peer_handoff").pin,source_peer_index:load("semantic_core1_source_peer_index").pin,scope:"EXACT_ONE_CODE1_HEAD_CORE_SUBJECT",review_scope:"Reuse the already closed exact source/math/API peer; no finite predicate or Lean source is reevaluated.",previous_source_packet:clone(b.source_packet),recent_originals_api:aa.pin,subject_history:ha.pin};
 n.scope=clone(c.scope);n.subjects=clone(c.subjects);n.imports=clone(c.imports);n.external=external;
 n.foundation_bundle.selected=clone(c.foundation_selected);n.original_objects=clone(c.original_objects);
 n.selected_official_modules=[];n.selected_std2_modules=[];n.source_reviews=[clone(c.source_peer)];
 n.required_synthetic_cases=36;n.stage_needs=clone(c.stage_needs);
 n.recent_originals_api=aa.pin;n.selected_recent_modules=clone(a.selected_modules);n.recent_originals=clone(a.original_objects);n.prior_recent_verifications=clone(a.batches);n.recent_metadata_bindings=clone(a.metadata_bindings);n.subject_history=clone(h);
 n.method={
  inventory_projection:"One exact current source header, its three fully qualified printed names, and the complete56-node closure of50 foundation plus5 other originals.",
  mathematical_source_review:"Existing closed source/math/API peer reused; no source proof, finite classifier or transition evaluated.",
  original_identity_policy:"All55 selected rows are byte-for-value projections of the frozen predecessor and readiness. Exact raw identity verification remains mandatory before installation.",
  recent_identity_policy:"Only ActualPackedCarryGates and PersistentThirdColumnSupport are selected from Native33; all33 outcomes,153 prior dependencies,full custody and historical qualification records remain bound in ten exact metadata files.",
  historical_identity_policy:"Full prior_official,basis,prior_std2_verification,std2_metadata_bindings,qualified Forward and all bounds remain unchanged. Current official and Std2 selections are empty.",
  subject_history_policy:"One first invocation, no prior failure, no repair, no qualification-gap reverification. Native19 and conditional13 sources and scopes are unchanged.",
  controller_inspection:"No controller or fixture invoked; executable gate and immutable activation remain Runtime/root duties.",
  original_payload_work:"NONE"
 };
 n.qualification={
  current_verification:"The one exact current source remains NOT_INVOKED and will be its first current-source invocation.",
  original_objects:"All55 selected records preserve exact source/object/transport/process/axiom/cost/qualification values. Two Native33 originals retain mandatory pending bounded decode/raw verification.",
  foundation_bundle:"Only selected changes from104 to50 exact rows; complete archive/inner/cache/locator/bounds remain unchanged.",
  historical_authentication:"Full historical official and Std2 descriptors and qualified Forward are preserved exactly; current official/Std2 selectors are empty.",
  no_authentication_reclassification:true,
  native195:"No Native195 diagnostic/raw object is adopted or promoted.",
  separate_native_scopes:"Native19, Native47 and conditional13 remain outside this one-subject scope.",
  mathematical_limit:"No new cap conclusion, missing-provider certificate or P196 verdict is supplied by this metadata.",
  prior_native33:"Complete33 results and153 prior-original history remain in exact retained RESULT/AUTH/RESTORATION/custody records.",
  original_shorter4238:"Consumed; outcome UNOBSERVED. No attempt/results read and no retry.",
  ready:false
 };
 n.history={
  complete_predecessor_restoration:ba.pin,predecessor_source_checkpoint:b.source_checkpoint,complete_previous_history:clone(b.history),
  previous_source_packet:clone(b.source_packet),previous_source_checkpoint_provenance:clone(b.source_checkpoint_provenance),
  previous_subjects:clone(b.subjects),previous_scope:clone(b.scope),previous_qualification:clone(b.qualification),previous_stage_needs:clone(b.stage_needs),previous_method:clone(b.method),
  previous_source_reviews:clone(b.source_reviews),previous_recent_originals_api:clone(b.recent_originals_api),previous_recent_originals:clone(b.recent_originals),previous_prior_recent_verifications:clone(b.prior_recent_verifications),previous_recent_metadata_bindings:clone(b.recent_metadata_bindings),previous_subject_history:clone(b.subject_history),
  previous_selected_official_modules:clone(b.selected_official_modules),previous_selected_std2_modules:clone(b.selected_std2_modules),
  original_native33_result:clone(a.metadata_bindings["RECENT_NATIVE33_RESULT.json"]),original_authentication:clone(a.metadata_bindings["RECENT_NATIVE33_AUTH.json"]),original_publication:clone(a.metadata_bindings["RECENT_NATIVE33_PUBLICATION.json"]),
  current_native33_full_history:clone(a.prior_native33_complete_history),current_native33_custody:clone(a.batches.native33.custody),
  all_selected_original_rows_exact:true,all_unselected_originals_retained_in_predecessor:true,
  full_prior_official_and_basis_preserved:true,qualified_forward_preserved:true,old_std2_descriptors_preserved:true,
  native19_and_conditional13_unchanged:true,shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_NO_ATTEMPT_READ_NO_RETRY"
 };
 n.execution=clone(b.execution);
 const preserved=["official_success_authentication_basis","prior_official","qualified_forward_original","prior_std2_verification","std2_metadata_bindings","limits","execution"];
 for(const key of preserved)ck("preserved."+key,eq(n[key],b[key]));
 for(const key of Object.keys(b.foundation_bundle).filter(k=>k!=="selected"))ck("preserved.foundation_transport."+key,eq(n.foundation_bundle[key],b.foundation_bundle[key]));
 ck("restoration.scope",eq(n.scope,c.scope));
 ck("restoration.current_selector2",eq(n.selected_recent_modules,a.selected_modules)&&n.recent_originals.length===2);
 ck("restoration.current_object_partition",n.foundation_bundle.selected.length===50&&n.original_objects.length===5);
 ck("restoration.subject_history",eq(n.subject_history,h));
 ck("restoration.source_reviews_flat",n.source_reviews.length===1&&Object.keys(n.source_reviews[0]).sort().join(",")==="bytes,git_blob,sha256");
 ck("restoration.no_subject_original_overlap",!n.original_objects.some(x=>x.module===n.subjects[0].module));
 const operations=[];
 for(const key of Object.keys(n))if(!eq(n[key],b[key]))operations.push({path:"/"+key,operation:Object.hasOwn(b,key)?"replace":"add",before_present:Object.hasOwn(b,key),before:clone(b[key]),after:clone(n[key])});
 function apply(start,inverse){const x=clone(start);for(const op of inverse?[...operations].reverse():operations){const k=op.path.slice(1);if(inverse&&!op.before_present)delete x[k];else x[k]=clone(inverse?op.before:op.after);}return x;}
 ck("inverse.whole_forward",eq(apply(b,false),n));ck("inverse.whole_reverse",eq(apply(n,true),b));
 const text=JSON.stringify(n,null,2)+"\n",pin=H.pin(text);
 const inv={schema:"p196-code1-head-core-restoration-whole-inverse-v1",before:ba.pin,after:pin,operations,operation_count:operations.length,forward_exact:true,reverse_exact:true,whole_before:ba.text,whole_after:text,preserved_top_fields:preserved,qualified_forward_unchanged:true,source_math_or_payload_invocations:0};
 const comparison={schema:"p196-code1-head-core-restoration-static-comparison-v1",inputs:{baseline:ba.pin,contract:ca.pin,readiness:ra.pin,recent_api:aa.pin,subject_history:ha.pin,source:sa.pin},projection:projectionPin,restoration:pin,counts:projection.counts,checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),original_rows:originals.map(row=>({module:row.module,role:oldFoundation.has(row.module)?"FOUNDATION":"OTHER",complete_row:row})),current_subject:c.subjects[0],import_graph:clone(c.imports),qualified_original_policy:"No qualification is upgraded. Exact whole raw verification remains mandatory before runner installation.",native_or_payload_invocations:0};
 return {projection,projectionText,projectionPin,restoration:n,text,pin,inverse:inv,comparison};
}