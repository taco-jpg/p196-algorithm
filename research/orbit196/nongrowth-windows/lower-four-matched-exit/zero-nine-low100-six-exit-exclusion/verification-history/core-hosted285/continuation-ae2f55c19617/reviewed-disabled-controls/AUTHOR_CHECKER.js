function checkNative285(I,C,A,K,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n";
 const check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const B=I.baseline,baseT=JSON.parse(B.template.body),T=JSON.parse(C.template.body),M=JSON.parse(C.manifest.body),BM=JSON.parse(B.manifest.body),D=JSON.parse(C.identities.body),BD=JSON.parse(B.identities.body);
 const addon=JSON.parse(I.addon.body),ad=JSON.parse(B.admission.body),peer=JSON.parse(I.peer.body),alias=JSON.parse(A.body),join=JSON.parse(K.body),delta=JSON.parse(C.executableDelta.body),meta=JSON.parse(C.metadataDelta.body);
 const py=x=>JSON.parse(x.replace(/("(?:\\.|[^"\\])*")|\b(True|False|None)\b/g,(m,s,k)=>s||({True:"true",False:"false",None:"null"}[k])));
 const target=py(C.runner.body.split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10))[0];
 const selected=py(C.runner.body.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice("SELECTED_PROVIDERS = ".length));
 const module="OneEightLow111ZeroNineLow100SixExitExclusionCore",donor="OneEightLow111ZeroNineLow100FiniteExitCore",ns="P196.Research.OneEightLow111ZeroNineLow100SixExitExclusion";
 for(const [name,r] of Object.entries({actualRunner:B.runner,actualWorkflow:B.workflow,actualTemplate:B.template,actualManifest:B.manifest,actualIdentities:B.identities,actualAdmission:B.admission,actualPeer:B.peer,currentSource:I.source,currentAudit:I.audit,currentSourcePeer:I.peer,addon:I.addon,currentRunner:C.runner,currentWorkflow:C.workflow,currentTemplate:C.template,currentManifest:C.manifest,currentIdentities:C.identities})){
  check("whole_pin_"+name,eq(H.fingerprint(r.body),r.pin));
 }
 const rgExpected=["CURRENT_TARGET","CURRENT_SCOPE_DESCRIPTION","OWNED_PACKET_PATH","CUSTODY_BYTES_SHA","CUSTODY_GIT","SELECTED_PROVIDERS","HISTORICAL_IDENTITY_COUNT","SELECTED_COUNT","CARRIER_COUNT","RESULT_SCHEMA","RESTORED_PROVIDER_COUNT","FINAL_PROVIDER_COUNT","SUCCESS_LABEL","ACTIVATION_STATUS","ACTIVATION_PROVIDER_COUNT","PHYSICAL_IDENTITY_FILENAME","CUSTODY_DESCRIPTION"];
 const wgExpected=["WORKFLOW_TITLE","OWNED_PACKET_PATHS","CONCURRENCY_SCOPE","CURRENT_STEP_DESCRIPTION","CURRENT_TEMP_PATH","RUNNER_HASHES","WORKFLOW_SELF_FETCH","PHYSICAL_IDENTITY_FILENAME","CUSTODY_BYTES_SHA","ARTIFACT_SCOPE"];
 for(const [name,before,after,ids] of [["HOSTED_RUNNER.py",B.runner.body,C.runner.body,rgExpected],["WORKFLOW.yml",B.workflow.body,C.workflow.body,wgExpected]]){
  const d=delta.documents.find(x=>x.name===name);
  check("exact_group_inventory_"+name,eq(d.groups.map(x=>x.id),ids));
  function apply(text,inverse){let v=text;for(const g of inverse?[...d.groups].reverse():d.groups){const a=inverse?g.after:g.before,b=inverse?g.before:g.after;if(v.split(a).length-1!==g.occurrences)throw Error("Nonunique changed span "+g.id);v=v.split(a).join(b);}return v;}
  check("whole_forward_"+name,apply(before,false)===after);
  check("whole_inverse_"+name,apply(after,true)===before);
  check("exact_document_pins_"+name,eq(d.preimage,H.fingerprint(before))&&eq(d.candidate,H.fingerprint(after)));
 }
 const at=(x,p)=>p.reduce((v,k)=>v[k],x),set=(x,p,v)=>{at(x,p.slice(0,-1))[p.at(-1)]=v;};
 function applyMetadata(body,name,inverse){
  let obj=JSON.parse(body);
  for(const op of (inverse?[...meta.operations].reverse():meta.operations).filter(x=>x.document===name)){
   if(op.kind==="append"){
    const arr=at(obj,op.path);
    if(inverse){if(arr.length!==op.index+1||!eq(arr[op.index],op.value))throw Error("Append inverse");arr.pop();}
    else{if(arr.length!==op.index)throw Error("Append forward");arr.push(clone(op.value));}
   }else{
    const kind=inverse?(op.kind==="add"?"delete":op.kind==="delete"?"add":op.kind):op.kind;
    const before=inverse?op.after:op.before,after=inverse?op.before:op.after,parent=at(obj,op.path.slice(0,-1)),key=op.path.at(-1);
    if(kind==="replace"){if(!eq(parent[key],before))throw Error("Replace precondition");parent[key]=clone(after);}
    else if(kind==="add"){if(Object.prototype.hasOwnProperty.call(parent,key))throw Error("Add precondition");parent[key]=clone(after);}
    else if(kind==="delete"){if(!eq(parent[key],before))throw Error("Delete precondition");delete parent[key];}
    else throw Error("Unknown metadata operation");
   }
  }
  for(const order of meta.orders.filter(x=>x.document===name).sort((a,b)=>b.path.length-a.path.length)){
   const v=at(obj,order.path),keys=inverse?order.before:order.after;
   if(Object.keys(v).length!==keys.length||keys.some(k=>!Object.prototype.hasOwnProperty.call(v,k)))throw Error("Order precondition");
   const z=Object.fromEntries(keys.map(k=>[k,v[k]]));if(order.path.length)set(obj,order.path,z);else obj=z;
  }
  return J(obj);
 }
 for(const [name,before,after] of [["CLOSED_ACCEPTED_OBJECT_MANIFEST.json",B.manifest.body,C.manifest.body],["ACCEPTED_OBJECT_IDENTITIES_62.json",B.identities.body,C.identities.body],["ACTIVATION.TEMPLATE.json",B.template.body,C.template.body]]){
  check("whole_metadata_forward_"+name,applyMetadata(before,name,false)===after);
  check("whole_metadata_inverse_"+name,applyMetadata(after,name,true)===before);
 }
 check("metadata_exact_counts",meta.documents.length===3&&meta.operation_count===222&&meta.order_group_count===14);
 check("all_prior57_carriers_exact",M.objects.length===58&&BM.objects.length===57&&BM.objects.every((x,i)=>eq(x,M.objects[i])));
 check("all_prior61_identities_exact",D.objects.length===62&&BD.objects.length===61&&BD.objects.every((x,i)=>eq(x,D.objects[i])));
 check("sole_new_exact_carrier",eq(M.objects.at(-1),addon.carrier));
 check("sole_new_exact_identity",eq(D.objects.at(-1),addon.identity));
 check("old_import_edges_exact",Object.keys(BM.accepted_imports).every(k=>eq(BM.accepted_imports[k],M.accepted_imports[k])));
 check("sole_new_import_edge",Object.keys(M.accepted_imports).length===58&&eq(M.accepted_imports[donor],addon.accepted_imports[donor])&&Object.keys(addon.accepted_imports).length===1);
 check("actual_addon_admission_binding",addon.identity.root_admission.git_blob_sha1===B.admission.pin.git_blob_sha1&&addon.identity.root_admission.sha256===B.admission.pin.sha256&&addon.identity.root_admission.bytes===B.admission.pin.bytes&&eq(addon.carrier.admission,addon.identity.root_admission));
 check("actual_addon_receipt_binding",["bytes","sha256","git_blob_sha1","permissions"].every(k=>addon.identity.actual_receipt[k]===ad.public_receipt[k]));
 check("actual_object_identity",["bytes","sha256","git_blob_sha1","permissions"].every(k=>addon.carrier.expected_object[k]===ad.object[k]&&addon.identity[k]===ad.object[k])&&addon.carrier.expected_object.module===ad.module&&addon.identity.module===ad.module);
 check("exact_original_nine_part_records",addon.carrier.encoding===ad.object.encoding&&addon.carrier.parts.length===ad.object.parts.length&&addon.carrier.parts.every((part,i)=>{const p={...part};delete p.commit;return eq(p,ad.object.parts[i])&&part.commit===addon.identity.root_admission.commit;}));
 check("new_part_count_and_commit",addon.carrier.parts.length===9&&addon.carrier.parts.every((p,i)=>p.order===i+1&&p.commit==="8322e21e52bbc216ca13c143f3afd98447bd9ff7"&&p.path.startsWith("research/checkpoints/zero-nine-low100-finite-exit-native282-admitted/objects/"+donor+"/")&&p.bytes>0&&p.bytes<=262144));
 check("closed_exact_totals",M.objects.reduce((n,r)=>n+r.parts.length,0)===241&&M.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===126112056);
 check("selected_exact_order",selected.length===58&&new Set(selected).size===58&&eq(selected,BM.objects.map(r=>r.module).concat(donor)));
 check("target_not_accepted_provider",!selected.includes(module)&&!Object.prototype.hasOwnProperty.call(M.accepted_imports,module)&&eq(M.target_order,[module]));
 let active=new Set(),visited=new Set();
 function visit(n){if(n==="Std")return;if(active.has(n))throw Error("Cyclic graph");if(visited.has(n))return;if(!Object.prototype.hasOwnProperty.call(M.accepted_imports,n))throw Error("Unresolved graph "+n);active.add(n);for(const d of M.accepted_imports[n])visit(d);active.delete(n);visited.add(n);}
 for(const d of target.source_imports)visit(d);
 check("minimal_full_import_closure",visited.size===58&&selected.every(n=>visited.has(n))&&eq(target.source_imports,[donor]));
 check("physical_custody_cross_bindings",M.physical_custody_sha256===C.identities.pin.sha256&&T.physical_custody_sha256===C.identities.pin.sha256&&C.runner.body.includes('PHYSICAL_CUSTODY = ('+C.identities.pin.bytes+', "'+C.identities.pin.sha256+'")')&&C.runner.body.includes('PHYSICAL_CUSTODY_GIT = "'+C.identities.pin.git_blob_sha1+'"'));
 check("manifest_cross_binding",eq(T.closed_manifest_pin,[C.manifest.pin.bytes,C.manifest.pin.sha256]));
 check("source_exact_pin",eq(target.source_pin,[I.source.pin.bytes,I.source.pin.sha256])&&target.source_git_sha1===I.source.pin.git_blob_sha1);
 check("audit_exact_pin",eq(target.audit_pin,[I.audit.pin.bytes,I.audit.pin.sha256])&&target.audit_git_sha1===I.audit.pin.git_blob_sha1);
 check("source_peer_complete_join",eq(peer.source,I.source.pin)&&eq(peer.full_literal_audit,I.audit.pin)&&peer.reviewer.agent===797&&peer.author.agent===952&&peer.decision==="PASS_SOURCE_ONLY_STRICT_NATIVE_PENDING");
 check("source_peer_counts_preserved",peer.counts.current_comparisons===256&&peer.counts.structural_comparisons===112&&peer.counts.necessary_scalar_cells===144&&peer.counts.assessments===18&&peer.author128_suite_rerun===false);
 check("actual_source_publication",target.source_origin_publication===I.notice.source_publication&&eq(target.source_origin,I.source.origin)&&eq(target.audit_origin,I.audit.origin)&&I.source.whole_readback===true&&I.audit.whole_readback===true);
 check("actual_source_peer_publication",target.source_review_blob===I.peer.pin.git_blob_sha1&&target.source_review_publication===I.notice.source_publication&&target.source_review_path===I.peer.origin.path&&eq(target.source_review_origin,I.peer.origin)&&I.peer.whole_readback===true);
 const imports=b=>b.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 check("exact_source_imports",eq(imports(I.source.body),target.source_imports));
 check("exact_audit_imports",eq(imports(I.audit.body),target.audit_imports)&&eq(target.audit_imports,[module]));
 const cmds=b=>b.split("\n").filter(l=>l.startsWith("#check ")||l.startsWith("#print axioms "));
 const query=c=>c.startsWith("#check ")?["check",ns+"."+c.slice(7)]:["axioms",ns+"."+c.slice(14)];
 check("source_command_inventory",eq(cmds(I.source.body),target.source_commands)&&target.source_commands.length===4&&eq(target.source_queries,target.source_commands.map(query)));
 check("audit_command_inventory",eq(cmds(I.audit.body),target.audit_commands)&&target.audit_commands.length===4&&eq(target.audit_queries,target.audit_commands.map(query)));
 check("actual_source_audit_namespace",I.source.body.includes("\nnamespace "+ns+"\n")&&I.audit.body.includes("\nnamespace "+ns+"\n")&&target.audit_queries.every(x=>x[1].startsWith(ns+".")));
 check("two_full_literals",target.literal_declarations===2&&(I.audit.body.match(/^theorem /gm)||[]).length===2&&eq(peer.counts.literal_inputs,[18,22]));
 check("template_authority_exact",eq(T.current_source_authority.source,I.source.pin)&&eq(T.current_source_authority.audit,I.audit.pin)&&eq(T.current_source_authority.source_peer,I.peer.pin)&&eq(T.current_source_peer,I.peer.pin));
 check("template_publication_exact",eq(T.required_source_publication_binding.source_origin,I.source.origin)&&eq(T.required_source_publication_binding.audit_origin,I.audit.origin)&&eq(T.required_source_publication_binding.genuine_peer_origin,I.peer.origin));
 check("template_actual_admitted_baseline",T.current_executed_baseline.head===ad.native.head&&T.current_executed_baseline.run===ad.native.run_id&&T.current_executed_baseline.job===ad.native.job_id&&eq(T.current_executed_baseline.runner,B.runner.pin)&&eq(T.current_executed_baseline.workflow,B.workflow.pin)&&eq(T.current_executed_baseline.genuine_control_review,B.peer.pin)&&eq(T.current_executed_baseline.admission,B.admission.pin));
 check("actual_three_gate_admission",ad.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&eq(ad.native.three_stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"])&&ad.current_root_intake.failed===0);
 check("inherited_resource_envelope",eq(T.limits,baseT.limits)&&T.runner_budget_seconds===750&&T.maximum_new_targets===1&&eq(T.zero_admission_export_provenance,baseT.zero_admission_export_provenance));
 check("provider_restore_only",eq(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:58,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 check("all_current_counts_match",T.required_selected_providers===58&&T.available_selected_providers===58&&T.required_historical_identities===62&&T.available_historical_identities===62&&T.final_encoded_parts===241&&T.final_decoded_bytes===126112056);
 check("fresh_disabled_template",T.enabled===false&&T.status==="DISABLED_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED"&&T.scope_id==="285core"&&T.current_revision==="285core");
 check("all_fresh_authority_null",["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"].every(k=>T[k]===null));
 check("operative_accounting_unset",T.prior_accounting.prior_consumed_seconds===null&&T.prior_accounting.all_column50_seconds===null&&T.prior_accounting.all_column50_known_lower_bound_seconds===null&&T.latest_root_accounting_observation.known_lower_bound_seconds===null&&T.latest_root_accounting_observation.exact_total_seconds===null&&T.latest_root_accounting_observation.operative_ledger===false);
 check("no_duplicate_baseline_charge",T.required_actual_parent282_admission.whole_runner_charge_seconds==="121.942603473"&&join.accounting.additional_charge===0&&join.accounting.actual282_whole_already_closed_once==="121.942603473");
 check("workflow_hash_join",C.workflow.body.split(C.runner.pin.sha256).length===3&&T.approved_runner_sha256===C.runner.pin.sha256&&T.approved_workflow_sha256===C.workflow.pin.sha256);
 check("owned_main_trigger",C.workflow.body.includes("    branches:\n      - main\n    paths:\n      - "+I.notice.target_root+"/ACTIVATION.json\n")&&C.workflow.body.includes("permissions: {}"));
 check("owned_workflow_self_binding",C.workflow.body.includes('workflow=fetch("'+I.notice.workflow+'",100000)'));
 check("actual_current_custody_filename",C.runner.body.includes('"control/ACCEPTED_OBJECT_IDENTITIES_62.json"')&&C.workflow.body.split("ACCEPTED_OBJECT_IDENTITIES_62.json").length===3&&!C.workflow.body.includes("ACCEPTED_OBJECT_IDENTITIES_61.json"));
 check("standard_and_helper_bytes_retained",T.standard_pins_sha256===baseT.standard_pins_sha256&&C.runner.body.slice(C.runner.body.indexOf("STANDARD_PINS = "),C.runner.body.indexOf("def validate_closed_manifest"))===B.runner.body.slice(B.runner.body.indexOf("STANDARD_PINS = "),B.runner.body.indexOf("def validate_closed_manifest")));
 const aliasMap=new Map(alias.required_current_files.map(x=>[x.path,x]));
 check("operative_source_alias",eq(aliasMap.get(I.notice.target_root+"/source/"+module+".lean.txt")?.pin,I.source.pin));
 check("operative_audit_alias",eq(aliasMap.get(I.notice.target_root+"/source/"+module+"Audit.lean.txt")?.pin,I.audit.pin)&&T.current_scope_qualification.audit_namespace===ns);
 check("operative_source_peer_alias",eq(aliasMap.get(I.notice.target_root+"/CURRENT_SOURCE_REVIEW.json")?.pin,I.peer.pin));
 check("operative_current_control_alias",T.operative_peer_alias===I.notice.target_root+"/CURRENT_CONTROL_REVIEW.json"&&alias.fresh_root_only_files[0].path===T.operative_peer_alias&&alias.fresh_root_only_files[0].pin===null);
 check("fresh_ACT_alias",alias.fresh_root_only_files[1].path===I.notice.target_root+"/ACTIVATION.json"&&alias.fresh_root_only_files[1].pin===null);
 check("current_closure_join_exact",eq(join.current.runner,C.runner.pin)&&eq(join.current.workflow,C.workflow.pin)&&eq(join.current.template,C.template.pin)&&eq(join.closure.current_manifest,C.manifest.pin)&&eq(join.closure.current_identities,C.identities.pin));
 check("author_actions_zero",Object.values(join.actions).every(x=>x===0)&&join.source_review.rerun===false&&join.retained_control_review.rerun===false);
 return{schema:"p196-native285-current-author-comparisons-v1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,qualification:"Current executable/metadata/closure/query/authority joins only. No source proof, historical control suite, payload decoding or native execution."};
}
