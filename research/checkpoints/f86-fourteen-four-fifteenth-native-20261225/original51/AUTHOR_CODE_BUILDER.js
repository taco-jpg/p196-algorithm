function buildFPPCode(I,C,H) {
 const J=x=>JSON.stringify(x,null,2)+"\n",F=C.files,R=C.rows,put=(p,s)=>{F[p]=s;R[p]={path:p,mode:"100644",...H.pins(s)};};
 let code=I.basefiles["run_gate.py"],workflow=I.basefiles["WORKFLOW.yml"];const groups=[],wgroups=[];
 const rep=(kind,name,before,after,occurrences=1)=>{const v=kind==="controller"?code:workflow,n=v.split(before).length-1;if(!before||n!==occurrences)throw Error(kind+" exact span "+name+" observed"+n);const z=v.split(before).join(after);(kind==="controller"?groups:wgroups).push({name,before,after,occurrences});if(kind==="controller")code=z;else workflow=z;};
 const schema="p196-r64-fourteen-fourth-pruning-fifth-native-v1",status="PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE";
 rep("controller","current_scope_docstring",
 '"""One ThirdColumn original17/14/five consumer; all50 admitted inputs including repaired Fourteen are restored without proof execution."""',
 '"""Three sequential full original17/14/five consumers: FourthColumn, Q14Pruning, FifthColumn. All51 admitted inputs, including original ThirdColumn, are restored without proof execution."""');
 const hs=code.indexOf("SCHEMA = "),he=code.indexOf("\n\ndef need(");
 const header=[
 "SCHEMA = '"+schema+"'","TASK = '"+I.claim.task.taskId+"'","BRANCH = '"+I.config.branch+"'","SCOPE = "+JSON.stringify(I.config.scope),
 "LIMITS = "+JSON.stringify(C.oldPins.limits),'CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original50/run_gate.py")',
 "EXACT_HELPERS = "+JSON.stringify(Object.fromEntries(["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].map(p=>[p,R[p].sha256]))),
 "RUNTIME_SHA = '"+R["runtime_manifest.json"].sha256+"'","RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'",
 "EXACT_TARGETS = "+JSON.stringify(C.targets.map(t=>[t.module,t.source_sha256,t.audit_sha256])),
 "EXACT_ENDPOINTS = "+JSON.stringify(Object.fromEntries(C.targets.map(t=>[t.module,t.endpoints[0]]))),
 "EXACT_TARGET_IMPORTS = "+JSON.stringify(Object.fromEntries(C.targets.map(t=>[t.module,t.source_imports]))),
 "EXACT_SOURCE_AUTHORITIES = "+JSON.stringify(C.sourceAuthorities),
 "EXACT_CONTRACTS = "+JSON.stringify(C.contracts),"EXACT_RETENTION_KEYS = "+JSON.stringify(C.retentionKeys),
 "THIRD_MODULE = '"+C.component.row.module+"'","THIRD_ENDPOINT = '"+C.component.row.original_acceptance.endpoints[0]+"'\n"
 ].join("\n");
 rep("controller","current_scope_routes_sources_and_authorities",code.slice(hs,he),header);
 rep("controller","original50_admission_and_current_source_boundaries",
 code.slice(code.indexOf("def validate_reviewed_original49("),code.indexOf("def preflight(")),I.authorityCode);
 rep("controller","genuine_three_source_preflight",code.slice(code.indexOf("def preflight("),code.indexOf("def bind_restored(")),I.preflightCode);
 rep("controller","exact51_restore_count",'and len(intake["modules"]) == 50, "Fifty original inputs were not restored")','and len(intake["modules"]) == 51, "Fifty-one original inputs were not restored")');
 rep("controller","accepted_third_receipt_count","accepted_fourteen_count=1,","accepted_fourteen_count=1, accepted_third_column_count=1,");
 rep("controller","exact_three_target_nine_stage_success_guard",
 '        need(len(record["targets"]) == 1 and len(record["stages"]) == 3\n'+
 '             and record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3\n'+
 '             and len(objects) == 1 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 1',
 '        need(len(record["targets"]) == 3 and len(record["stages"]) == 9\n'+
 '             and record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9\n'+
 '             and len(objects) == 3 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 3');
 rep("controller","success_scope_receipt",
 'Only the ThirdColumn full original17/14/five endpoint. Exactly50 admitted inputs, including the repaired Fourteen original object, remain unchanged. All historical failures remain preserved. No accepted theorem/model reexecution, canonical ledger/key or main publication.',
 'Only the three full original17/14/five endpoints FourthColumn, Q14Pruning, FifthColumn in that order. Exactly51 admitted inputs, including original ThirdColumn, remain unchanged. Stop at the first failed stage and retain every earlier new object. All historical failures remain preserved. No accepted theorem/model reexecution, canonical ledger/key or main publication.');
 const wsubs=[
 ["dedicated_workflow_route","f86-fourteen-third-column","f86-fourteen-fourth-pruning-fifth"],
 ["dedicated_output_schema_prefix","r64-fourteen-third-column","r64-fourteen-fourth-pruning-fifth"],
 ["bootstrap_count","Preserve and verify exact fifty-input bootstrap","Preserve and verify exact fifty-one-input bootstrap"],
 ["bootstrap_message","Disabled or mismatched ThirdColumn same-history gate","Disabled or mismatched Fourth-Pruning-Fifth same-history gate"],
 ["historical_controller_AST_path","original49/run_gate.py","original50/run_gate.py"],
 ["quoted_three_target_stage_title","Verify ThirdColumn only: one new module and one complete endpoint","Verify Fourth then Pruning then Fifth: three new modules and three complete endpoints"]
 ];
 for(const[n,a,b]of wsubs)rep("workflow",n,a,b,workflow.split(a).length-1);
 const oldAllowed=workflow.split("\n").find(x=>x.trim().startsWith("allowed_objects="));
 const prefix="r64-fourteen-fourth-pruning-fifth-native/";
 const objects=C.targets.map(t=>prefix+"objects/"+t.module.replaceAll(".","/")+".olean");
 rep("workflow","only_three_new_exportable_objects",oldAllowed,"          allowed_objects={"+objects.map(x=>JSON.stringify(x)).join(",")+"}");
 const ps=workflow.indexOf("          text_targets={"),pe=workflow.indexOf("          try:\n",ps),oldProjection=workflow.slice(ps,pe);
 const projected={"r64-fourteen-fourth-pruning-fifth-bootstrap.log":null};
 for(const t of C.targets){const path=t.module.replaceAll(".","/"),short=t.module.split(".").at(-1);projected[prefix+"objects/"+path+".olean"]=null;
 projected[prefix+"lean/"+path+".lean"]={bytes:t.source_bytes,sha256:t.source_sha256};
 projected[prefix+"lean/Audits/"+short+".lean"]={bytes:t.audit_bytes,sha256:t.audit_sha256};
 for(const stage of ["compile","official_replay","imported_audit"])projected[prefix+"evidence/"+short+"."+stage+".log"]=null;}
 projected[prefix+"evidence/run.json"]=null;projected["r64-fourteen-fourth-pruning-fifth-native-export-manifest.json"]=null;
 const block="          text_targets={\n"+Object.entries(projected).map(([p,v])=>"              "+JSON.stringify(p)+":"+(v===null?"None":JSON.stringify(v))+",").join("\n")+"\n          }\n";
 rep("workflow","exact21_original_projected_paths_and_source_audit_pins",oldProjection,block);
 for(const[k,old,current,gs]of [["controller",I.basefiles["run_gate.py"],code,groups],["workflow",I.basefiles["WORKFLOW.yml"],workflow,wgroups]]){
  let back=current;for(const g of gs.slice().reverse()){if(back.split(g.after).length-1!==g.occurrences)throw Error(k+" inverse count "+g.name);back=back.split(g.after).join(g.before);}if(back!==old)throw Error(k+" whole inverse");
 }
 const begin="        def stage(",end='        need(len(record["targets"])',span=s=>s.slice(s.indexOf(begin),s.indexOf(end)),unit=span(code);
 if(unit!==span(I.basefiles["run_gate.py"])||H.pins(unit).bytes!==3921||H.pins(unit).sha256!=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4")throw Error("Native unit differs");
 put("run_gate.py",code);put("WORKFLOW.yml",workflow);
 put("CONTROLLER_DELTA.json",J({schema:1,baseline:I.config.baseline,baseline_file:"original50/run_gate.py",before:H.pins(I.basefiles["run_gate.py"]),after:H.pins(code),groups,whole_forward_inverse:true}));
 put("WORKFLOW_DELTA.json",J({schema:1,baseline:I.config.baseline,baseline_file:"original50/WORKFLOW.yml",before:H.pins(I.basefiles["WORKFLOW.yml"]),after:H.pins(workflow),groups:wgroups,whole_forward_inverse:true,resources_helpers_and_projection_bounds_unchanged:true}));
 put("NATIVE_BODY_BINDING.json",J({schema:1,baseline:I.config.baseline,current_file:"run_gate.py",baseline_file:"original50/run_gate.py",begin_marker:begin,end_marker:end,native_stage_body:H.pins(unit),unchanged:true,scope:I.config.scope,limits:C.oldPins.limits,runtime:C.oldPins.runtime,old_accepted_proof_processes:0,stop_first_failure:true,earlier_new_object_preservation:true}));
 put("INDEPENDENT_CONTROL_REVIEW.json",J({schema:1,status:"PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW",scope:I.config.scope,native_acceptance:null,control_author:"root/cap_continuation",source_review_status:"All three genuine source reviews are bound; native acceptance remains absent.",root_only_activation:true}));
 const pins={...JSON.parse(JSON.stringify(C.oldPins)),schema,enabled:false,new_scope:I.config.scope,closure:{file:"accepted_imports.json",sha256:R["accepted_imports.json"].sha256,expected_import_count:51},
 targets:C.targets,control_review:{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:R["INDEPENDENT_CONTROL_REVIEW.json"].sha256},native_task_fence:I.claim.task.fence,
 activation_blockers:["Genuine current independent control review","Root finalization/live claim and unused route verification"],
 proposed_branch:I.config.branch,proposed_workflow:I.config.workflow,source_authorities:C.sourceAuthorities,current_source_commits:I.sourceSpecs.map(x=>x.candidate),prior_native_bootstrap:I.config.baseline,
 accepted51_root_acceptance_commit:I.config.third_acceptance,accepted_third_column_custody_commit:I.config.third_custody,
 original_accepted50_bootstrap:{commit:I.config.baseline,root:I.config.baseline_root,packet_tree:I.config.baseline_packet},files:{}};
 const configGroups=[];for(const key of [...new Set([...Object.keys(C.oldPins),...Object.keys(pins)])].filter(k=>k!=="files").sort())if(H.canon(C.oldPins[key])!==H.canon(pins[key]))configGroups.push({key,had_before:Object.hasOwn(C.oldPins,key),before:C.oldPins[key]===undefined?null:C.oldPins[key],had_after:Object.hasOwn(pins,key),after:pins[key]===undefined?null:pins[key]});
 put("CONFIG_DELTA.json",J({schema:1,baseline:I.config.baseline,groups:configGroups,files_map_rule:"The complete actual2229-body ThirdColumn50 baseline is retained unchanged under original50/. All new bodies and aliases are enumerated by current maps.",whole_non_file_inverse:true}));
 return {...C,files:F,rows:R,pins,required_status:status,controller_groups:groups.length,workflow_groups:wgroups.length,config_groups:configGroups.length,projection:projected};
}