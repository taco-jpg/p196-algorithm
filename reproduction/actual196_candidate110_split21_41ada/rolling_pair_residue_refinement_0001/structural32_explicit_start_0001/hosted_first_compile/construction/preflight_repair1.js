function prepareStructural32PreflightRepair1(I,H) {
  "use strict";
  const clone=x=>JSON.parse(JSON.stringify(x)), jraw=x=>JSON.stringify(x,null,2)+"\n";
  const old=I.raws, out={}, deltas=[], newChecks=[];
  const read=p=>JSON.parse(old[p]), pin=p=>H.pinText(out[p]===undefined?old[p]:out[p]);
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,pass,evidence){const r={name,pass:!!pass,evidence};newChecks.push(r);if(!pass)throw Error("Current preparation comparison: "+name);}
  function jsonChanges(a,b,path=""){
    if(same(a,b))return[];
    const ao=a!==null&&typeof a==="object"&&!Array.isArray(a),bo=b!==null&&typeof b==="object"&&!Array.isArray(b);
    if(ao&&bo){const z=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)])){const p=path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1");if(!(k in a))z.push({op:"add",path:p,value:clone(b[k])});else if(!(k in b))z.push({op:"remove",path:p,old:clone(a[k])});else z.push(...jsonChanges(a[k],b[k],p));}return z;}
    return[{op:"replace",path,old:clone(a),value:clone(b)}];
  }
  function save(p,raw,reason,operations){
    if(typeof old[p]!=="string")throw Error("Missing exact donor source "+p);
    if(raw===old[p])throw Error("Unchanged path proposed "+p);
    if(operations && operations.some(o=>o.kind==="APPEND_RECORDED_SUFFIX")) operations=[{from:old[p],to:raw,count:1}];
    out[p]=raw;
    deltas.push({path:p,reason,before:H.pinText(old[p]),after:H.pinText(raw),encoding:"utf-8",kind:p.endsWith(".json")?"CANONICAL_JSON_POINTER_DELTA":"EXACT_TEXT_OPERATIONS",operations:operations||jsonChanges(read(p),JSON.parse(raw)),inverse_operations:operations?operations.slice().reverse().map(o=>({from:o.to,to:o.from,count:o.count})):null,old_raw_alias:"history/before_preflight_repair1/"+p});
  }
  function saveJ(p,obj,reason){check(p+" donor canonical JSON",old[p]===jraw(read(p)),{path:p});save(p,jraw(obj),reason);}
  function replace(raw,from,to,count){const n=raw.split(from).length-1;if(n!==count)throw Error("Literal count "+n+" / "+count+": "+from);return raw.split(from).join(to);}
  const plan0=read("plan.json"),manifest0=read("source_manifest.json"),inv0=read("history/parent_source_inventory.json");
  const oldActual=clone(I.custody.actual);
  const closed={actual:oldActual,complete_custody:{commit:I.scope.custody_commit,tree:I.scope.custody_tree,prefix:I.scope.custody_prefix,manifest:I.custody_manifest_pin},original_requests:1,decoder_invocations:1,archive_requests:0,permanently_closed:true,compile_helper_invocations:0,official_helper_invocations:0,restoration_calls:0,phase:"SOURCE_AND_DISPATCH_PREFLIGHT",error_class:"KeyError",failure_export:I.failure_pins.coordinator_failure,dependency_export:I.failure_pins.dependency_readback,exception_message_captured:false};
  check("missing canonical commit identified",!Object.prototype.hasOwnProperty.call(inv0,"commit"),{keys:Object.keys(inv0)});
  check("existing source_commit and prefix exact",inv0.source_commit===plan0.compile_preparation_commit&&inv0.prefix===plan0.parent_source_prefix,{source_commit:inv0.source_commit,prefix:inv0.prefix});
  check("seven actual parent-source paths",inv0.files.length===7&&I.parent_source_published.paths===7&&I.parent_source_donor.paths===7&&I.parent_source_published.status==="PASS"&&I.parent_source_donor.status==="PASS",{published:I.parent_source_published.owned_tree,donor:I.parent_source_donor.owned_tree});
  const inv={commit:inv0.source_commit,...inv0};
  saveJ("history/parent_source_inventory.json",inv,"Add the canonical commit key consumed by coordinator context; retain source_commit, prefix and every exact file row.");
  let wf=old["workflow.yml.draft"];
  const wops=[
    {from:"name: RollingPairResidueMemory32_0001 first compile and same-object verification",to:"name: RollingPairResidueMemory32_0001 preflight repair 1 and same-object verification",count:1},
    {from:plan0.branch,to:I.scope.new_branch,count:1},
    {from:"group: research-41ada-rolling-pair-residue-memory32-0001-first-compile",to:"group: research-41ada-rolling-pair-residue-memory32-0001-preflight-repair1",count:1},
    {from:plan0.workflow_path,to:I.scope.new_workflow,count:1},
    {from:"name: p196-rolling-pair-residue-memory32-0001-first-compile-first-compile-",to:"name: p196-rolling-pair-residue-memory32-0001-preflight-repair1-first-compile-",count:1}
  ];
  for(const op of wops)wf=replace(wf,op.from,op.to,op.count);
  save("workflow.yml.draft",wf,"Reserve a distinct reviewed branch, workflow, concurrency group and artifact label; commands, limits and sparse-checkout bodies unchanged.",wops);
  for(const p of ["owned_decoder/binding_contract.json","original_intake_contract.json"]){
    const x=read(p);x.branch=I.scope.new_branch;x.workflow_path=I.scope.new_workflow;
    x.current_scope="STRUCTURAL32_PREFLIGHT_REPAIR1_NOT_ACTIVATED";
    x.prior_actual_scope=closed;
    x.prior_scope_not_reopened=true;
    saveJ(p,x,"Bind the new distinct attempt while preserving the permanently closed actual preflight failure.");
  }
  const plan=clone(plan0);
  plan.branch=I.scope.new_branch;plan.workflow_path=I.scope.new_workflow;
  plan.workflow_sha256=pin("workflow.yml.draft").sha256;
  plan.parent_source_inventory_sha256=pin("history/parent_source_inventory.json").sha256;
  plan.owned_decoder_contract_sha256=pin("owned_decoder/binding_contract.json").sha256;
  plan.old_target_attempts=1;plan.current_source_attempts=0;
  plan.preflight_repair={name:"parent_inventory_commit_repair1",donor_operations_commit:I.scope.donor_commit,donor_source_manifest:H.pinText(old["source_manifest.json"]),source_program_changes:"Coordinator plan digest and seven-file diagnostic label only; no proof or runtime implementation change.",mathematical_source_unchanged:true,prior_target_compile_calls:0,prior_actual_scope:closed,prior_review:I.prior_review,current_peer_required:true,Root_adoption_required:true,execution_authorized:false};
  saveJ("plan.json",plan,"Bind corrected inventory, distinct workflow and decoder contract; retain exact mathematical source/imports/resources and old actual failure.");
  const cops=[{from:"PLAN_SHA = '"+H.pinText(old["plan.json"]).sha256+"'",to:"PLAN_SHA = '"+pin("plan.json").sha256+"'",count:1},{from:"Eleven exact published current mathematical-source custody inputs",to:"Seven exact published current mathematical-source custody inputs",count:1}];
  let co=old["run_first_compile.py"];for(const op of cops)co=replace(co,op.from,op.to,op.count);
  save("run_first_compile.py",co,"Bind the new exact plan; correct only the descriptive seven-file label. The parent-inventory predicate remains unchanged.",cops);
  const requiredExtra={preflight_repair:"parent_inventory_commit_repair1",parent_source_inventory_sha256:pin("history/parent_source_inventory.json").sha256,parent_source_inventory_commit:inv.commit,parent_source_prefix:inv.prefix,parent_source_files:7,prior_actual_scope_closed:true,prior_target_compile_calls:0,branch:I.scope.new_branch,workflow_path:I.scope.new_workflow};
  const requiredOpsCount=Object.keys({...read("review_request.json").required_review_fields,...requiredExtra}).length;
  const requiredDecoderExtra={preflight_repair:"parent_inventory_commit_repair1",prior_actual_scope_closed:true};
  const requiredDecoderCount=Object.keys({...read("owned_decoder/review_request.json").required_review_fields,...requiredDecoderExtra}).length;
  for(const p of ["activation_dispatch_contract.json","metadata/named_dispatch_fields.json"]){
    const x=read(p);
    for(const b of x.bindings)if(out[b.path]!==undefined)b.identity=pin(b.path);
    if(p==="activation_dispatch_contract.json"){x.branch=I.scope.new_branch;x.workflow_path=I.scope.new_workflow;x.required_review_fields_count=requiredOpsCount;x.required_decoder_review_fields_count=requiredDecoderCount;}
    x.current_scope="STRUCTURAL32_PREFLIGHT_REPAIR1_NOT_ACTIVATED";
    x.prior_actual_scope_closed=true;
    saveJ(p,x,"Propagate exact current plan/coordinator/workflow/decoder-contract identities; leave manifest self-hash runtime-bound.");
  }
  const config=read("metadata/current_construction_config.json");config.branch=I.scope.new_branch;config.workflow_path=I.scope.new_workflow;config.current_preflight_repair=clone(plan.preflight_repair);
  saveJ("metadata/current_construction_config.json",config,"Identify the current inert repair separately from the source-freeze donor construction.");
  const custody=read("metadata/source_only_custody.json");custody.all_structural32_actual_values_scope="CURRENT_PREFLIGHT_REPAIR1_ONLY";custody.prior_actual_scope=closed;
  saveJ("metadata/source_only_custody.json",custody,"Keep future actual fields null; distinguish the saved closed preflight attempt.");
  const boundary=read("source_only_boundary.json");boundary.current_scope="STRUCTURAL32_PREFLIGHT_REPAIR1_NOT_ACTIVATED";boundary.prior_actual_scope=closed;boundary.current_operations_parent=I.scope.donor_commit;boundary.branch=I.scope.new_branch;boundary.workflow_path=I.scope.new_workflow;
  saveJ("source_only_boundary.json",boundary,"Bind current source-only repair and prior closed actual scope without promoting proof acceptance.");
  const scope=read("scope_and_acceptance_contract.json");scope.current_scope="STRUCTURAL32_PREFLIGHT_REPAIR1_NOT_ACTIVATED";scope.no_prior_current_target_execution=false;scope.prior_target_compile_calls=0;scope.prior_actual_scope=closed;
  saveJ("scope_and_acceptance_contract.json",scope,"Record the actual prior preflight execution honestly while retaining zero target compiler calls.");
  const adoption={schema:"p196.structural32.preflight_repair1.validation_adoption.v1",status:"HISTORICAL_PASSES_RETAINED_CURRENT_DELTA_REVIEW_REQUIRED",historical_validation_adoption:{path:"history/before_preflight_repair1/metadata/current_validation_adoption.json",...H.pinText(old["metadata/current_validation_adoption.json"])},prior_accepted_operations:clone(I.prior_review),missed_consumed_field:"parent_inventory.commit",old_comparisons_replayed:0,current_comparison_source:"construction/preflight_repair1.js",current_outer_comparison_source:"validation/check_preflight_repair1_current_bindings.js",current_outer_comparison_result:"validation/preflight_repair1_current_bindings.json",current_target_uncompiled:true,current_actual_tuple:null,subject_evaluations:0,execution_authorized:false};
  saveJ("metadata/current_validation_adoption.json",adoption,"Preserve donor checks as historical accepted evidence and state the newly covered preflight defect explicitly.");
  save("README.md",old["README.md"]+"\n## Preflight repair 1\n\nThe prior 52157447028 / 161282301158 attempt stopped in SOURCE_AND_DISPATCH_PREFLIGHT with KeyError before restoration, compilation or official verification. The original exception message was not captured. Exact source inspection identifies the missing parent inventory `commit` key; the existing `source_commit` and `prefix` are correct. All seven published parent-source bodies and donor paths are preserved.\n\nThis inert child adds the canonical key, binds a distinct `"+I.scope.new_branch+"` workflow, and retains the actual failure plus the prior 1787 accepted source comparisons. Those comparisons did not cover the missing consumed field. No old comparison, original, decoder or proof was replayed. The 9311-byte Lean source, 14 accepted imports, 15-module closure, seven endpoints and 60-second / 8-GiB / one-thread / stack-262144 limits are unchanged. Root owns independent adoption and any later activation; all current actual fields remain null.\n","Describe the exact operational repair and preserved actual boundary.",[{from:"",to:"",count:0,kind:"APPEND_RECORDED_SUFFIX",suffix:"SEE_EXACT_FORWARD_TEXT_DELTA"}]);
  const diagnosis={schema:"p196.structural32.preflight_repair1.diagnosis.v1",status:"EXACT_SAVED_SOURCE_MISMATCH_IDENTIFIED_NO_SUBJECT_EXECUTION",actual_failure:closed,source_evidence:{coordinator:{...H.pinText(old["run_first_compile.py"]),line:261,expression:"parent_inventory['commit'] == plan['compile_preparation_commit']"},inventory:{...H.pinText(old["history/parent_source_inventory.json"]),keys:Object.keys(inv0),missing:["commit"],present_and_correct:["source_commit","prefix","files","source_file_count"]},expected_commit:plan0.compile_preparation_commit,expected_prefix:plan0.parent_source_prefix,expected_files:7},observed_error_text:null,diagnosis_scope:"The saved KeyError location and absent consumed commit key establish the source-level preflight mismatch. The original exception message was not exported and is not reconstructed.",prior_review:clone(I.prior_review),correction:"Add commit equal to the exact published source_commit; preserve all seven entries. Correct the descriptive Eleven label to Seven, with predicate logic unchanged.",mathematical_source_changed:false,proof_failure_claim:false,current_subject_calls:0,current_original_calls:0,current_decoder_calls:0,P196:"UNRESOLVED"};
  out["metadata/preflight_repair1_diagnosis.json"]=jraw(diagnosis);
  out["derivation/preflight_repair1/parent_source_published_readback.json"]=jraw(I.parent_source_published);
  out["derivation/preflight_repair1/parent_source_donor_readback.json"]=jraw(I.parent_source_donor);
  out["derivation/preflight_repair1/parent_source_raw_identities.json"]=jraw({schema:"p196.structural32.preflight_repair1.seven_source_raw_identities.v1",source_commit:inv.commit,prefix:inv.prefix,files:I.parent_raw_identities,scope:"Exact text custody only; no Lean source/proof evaluation."});
  out["metadata/preflight_repair1_closed_scope.json"]=jraw(closed);
  const currentPins=Object.fromEntries(Object.entries(out).map(([p,r])=>[p,H.pinText(r)]));
  return{schema:"p196.structural32.preflight_repair1.prepared_core.v1",texts:out,deltas,current_pins:currentPins,closed_scope:closed,required_ops_extra:requiredExtra,required_decoder_extra:requiredDecoderExtra,required_ops_count:requiredOpsCount,required_decoder_count:requiredDecoderCount,new_checks:newChecks,construction_subject_calls:0,source_program_evaluations:0};
}
