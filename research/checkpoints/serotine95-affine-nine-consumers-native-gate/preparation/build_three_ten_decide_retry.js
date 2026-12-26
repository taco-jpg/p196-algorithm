function buildThreeTenDecideRetry(I,H,pythonRegions){
"use strict";
const checks=[],files={},C=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok){const e=new Error(id);e.executed_checks=checks;throw e;}};
const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
const canonical=x=>JSON.stringify(sorted(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
const B=I.baseline_files,P=I.identity.prefix,put=(n,t)=>{C("unique generated file "+n,files[n]===undefined);files[n]=t;};
const pin=r=>({commit:r.commit,path:r.path,...r.pin}),bound=(t,p)=>{const h=H(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const baseScope=JSON.parse(B["scope.json"].content),baseContract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content),baseLineage=JSON.parse(B["NATIVE_ATTEMPT_LINEAGE.json"].content);
C("exact inactive measured base",I.identity.inactive_base==="02c98ee1433b3b14993dd53c6ea7f1fab827209b"&&I.identity.inactive_tree==="0865d6cbb57171eb5e0ebc270888646f58457543");
C("exact executed THREE baseline",I.identity.baseline_core==="280f4a527161fb41d599ad8e437e87901a23a3e4"&&I.identity.baseline_final==="9b0b0e4637106feed170420da76b8e98d18eb993");
for(const [name,r] of Object.entries(B)){
 C("complete baseline pin "+name,bound(r.content,r.pin),r.pin);
 const m=I.baseline_final_directory.find(x=>x.path===r.path);C("baseline actual final path "+name,!!m&&m.sha===r.pin.git_blob&&m.size===r.pin.bytes);
 const n=I.inactive_directory.find(x=>x.path===r.path);if(name!=="scope.json")C("actual inactive bytes unchanged "+name,!!n&&n.sha===r.pin.git_blob&&n.size===r.pin.bytes);
}
C("old111 subtree exact",I.original_member_subtree.baseline.sha===I.original_member_subtree.inactive.sha&&I.original_member_subtree.inactive.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
for(const [label,record] of [["independent",I.baseline_peer],["root",I.baseline_root]]){
 C("actual baseline review pin "+label,bound(record.content,record.pin),pin(record));
 const r=JSON.parse(record.content);C("baseline review schema/status "+label,r.schema===baseContract.required_schema&&r.status===baseContract.required_status&&r.checks_failed===0&&r.blockers.length===0);
 C("baseline review exact source core "+label,r.reviewed_commit===I.identity.baseline_core&&r.source_snapshot===I.identity.baseline_core);
 C("baseline review exact counts "+label,r.new_module_count===3&&r.new_endpoint_count===3&&r.new_native_stages===9&&r.old_module_count===6);
 for(const [role,name] of Object.entries(roles))C("baseline reviewed role "+label+"/"+role,bound(B[name].content,r[role]));
}
C("saved original result hash",bound(I.failure.result.content,I.failure.result.pin),pin(I.failure.result));
C("saved original errors hash",bound(I.failure.errors.content,I.failure.errors.pin),pin(I.failure.errors));
const result=JSON.parse(I.failure.result.content);
C("actual original identity",result.identity.run_id===52015548580&&result.identity.job_id===160827629058&&result.identity.run_attempt===1&&result.identity.head==="94184bec07439731de23d2394e1cc76213dd6d04");
C("actual75 parser checks attributed",result.checks_passed===75&&result.checks_failed===0&&result.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE");
C("failed zero accepted partition",result.accepted.length===0&&result.accepted_module_count===0&&result.accepted_endpoint_count===0&&eq(result.partition.failed,[baseScope.targets[0].module])&&eq(result.partition.unattempted,baseScope.targets.slice(1).map(x=>x.module)));
C("only first strict compile attempted",result.stages.length===1&&result.stages[0].name==="01-compile"&&result.stages[0].returncode===1&&["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(x=>result.stages[0].command.includes(x)));
C("error recovery axioms rejected",result.failed_stage_axiom_diagnostics.every(x=>!x.accepted)&&result.failed_stage_axiom_diagnostics[0].contains_unapproved_axioms);
C("four measured diagnostics preserved",[...I.failure.errors.content.matchAll(/\.lean:(\d+):(\d+): error: no goals to be solved/g)].map(x=>x[1]+":"+x[2]).join(",")==="234:4,249:6,254:6,259:6");
const executed=JSON.parse(I.executed_scope.content);
C("actual executed scope hash",bound(I.executed_scope.content,I.executed_scope.pin)&&I.inactive_directory.find(x=>x.name==="scope.json").sha===I.executed_scope.pin.git_blob);
C("executed source core and target identities",executed.source_commit===I.identity.baseline_core&&eq(executed.targets,baseScope.targets));
const allowedFrozen=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review"]);
C("executed scope only authorized freeze leaves",Object.keys(baseScope).every(k=>allowedFrozen.has(k)||eq(baseScope[k],executed[k])));
const targets=clone(baseScope.targets),types=JSON.parse(B["FULL_TYPE_INVENTORY.json"].content),sourceBindings=JSON.parse(B["SOURCE_API_BINDINGS.json"].content);
C("three selected source triples",I.current_source_triples.length===3&&targets.length===3&&types.modules.length===3);
for(let i=0;i<3;i++){
 const x=I.current_source_triples[i],old=I.baseline_source_triples[i],t=targets[i],r=JSON.parse(x.peer.content);
 for(const role of ["source","audit","peer"])C("selected exact original text "+i+"/"+role,bound(x[role].content,x[role].pin),pin(x[role]));
 C("selected genuine source report "+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===x.source.commit&&r.checks_failed===0&&r.blockers.length===0);
 C("selected paired origins "+i,x.source.commit===x.audit.commit&&r.source.commit===x.source.commit&&r.audit.commit===x.audit.commit);
 C("selected report source/audit pins "+i,bound(x.source.content,r.source)&&bound(x.audit.content,r.audit)&&r.source.git_blob_sha1===x.source.pin.git_blob&&r.audit.git_blob_sha1===x.audit.pin.git_blob);
 C("selected exact module endpoint "+i,r.module===t.module&&eq(r.endpoints,t.endpoints)&&t.endpoints.length===1);
 const full=t.endpoints[0],short=full.split(".").pop(),sm=new RegExp("^theorem "+short+"\\b","m").exec(x.source.content),am=/^example\b/m.exec(x.audit.content);
 C("literal source and audit declaration "+i,!!sm&&!!am);
 const raw=x.source.content.slice(sm.index+sm[0].length,x.source.content.indexOf(":=",sm.index+sm[0].length));
 const expanded=x.audit.content.slice(am.index+am[0].length,x.audit.content.indexOf(":=",am.index+am[0].length));
 C("literal full raw source/audit equality "+i,raw===expanded&&raw===r.raw_public_types[full]&&expanded===r.raw_expanded_types[full]);
 C("literal full trimmed API equality "+i,raw.trim()===r.full_public_types[full]&&expanded.trim()===r.full_expanded_types[full]&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 C("current public type inventory unchanged "+i,types.modules[i].raw_public_types[full]===raw&&types.modules[i].full_public_types[full]===raw.trim());
 C("exact caller count "+i,r.argument_order[full].length===[13,9,13][i]&&r.explicit_argument_counts[full]===[13,9,13][i]);
 const imports=[...x.source.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 C("direct source imports exact "+i,eq(imports,t.imports)&&eq(imports,r.direct_imports));
 C("current source has no admitted placeholders "+i,!/\b(?:sorry|admit|axiom)\b/.test(x.source.content.replace(/^#print axioms.*$/gm,"")));
 if(i===0){
  C("exact repaired first pair",x.source.commit==="2e659479acbd32ef7e75045cfe2ab7c2d1f1b318"&&x.peer.commit===I.identity.new_source_peer);
  const d=JSON.parse(I.repair_delta.content);
  C("four-line repair binds original and current source",d.exact_source_before===old.source.content&&d.exact_source_forward===x.source.content&&x.source.pin.bytes-old.source.pin.bytes===-50&&d.frames.length===4);
  let f=old.source.content,z=x.source.content;for(const k of d.frames){C("repair forward frame unique "+k.id,f.split(k.before).length===2);f=f.replace(k.before,k.after);}for(const k of [...d.frames].reverse()){C("repair inverse frame unique "+k.id,z.split(k.after).length===2);z=z.replace(k.after,k.before);}C("complete source repair inverse",f===x.source.content&&z===old.source.content);
  C("entire paired audit unchanged",x.audit.content===old.audit.content);
  C("genuine current review retains native pending",r.native_acceptance===false&&r.actual_saved_failure.identity.run_id===result.identity.run_id&&r.proof_preservation.entire_public_proof_unchanged===true);
  for(const role of ["source","audit"]){const a=x[role];t[role+"_origin_commit"]=a.commit;t[role+"_origin_path"]=a.path;t[role+"_bytes"]=a.pin.bytes;t[role+"_sha256"]=a.pin.sha256;t[role+"_git_blob"]=a.pin.git_blob;}
  t.original_source_review={...pin(x.peer),local_file:t.original_source_review.local_file};
  const zbind=sourceBindings.targets[i];zbind.source_origin=pin(x.source);zbind.audit_origin=pin(x.audit);zbind.source_review=clone(t.original_source_review);
  sourceBindings.authorship.source_authors[i].genuine_source_peer=pin(x.peer);
  sourceBindings.authorship.source_authors[i].prior_participation="R126 authored older accepted FiveNine donor material and prior static provider reviews. R134 authored the measured four-line tactic repair. R126 genuinely reviewed the exact current pair at 991d779; this preparation copies its unchanged source and report. No mathematical proof is reexecuted.";
 }else C("later source audit review triples unchanged "+i,x.source.content===old.source.content&&x.audit.content===old.audit.content&&x.peer.content===old.peer.content&&eq(t,baseScope.targets[i]));
 C("selected source exact copied origin "+i,t.source_origin_commit===x.source.commit&&t.audit_origin_commit===x.audit.commit&&t.original_source_review.commit===x.peer.commit&&t.source_or_audit_edited===false);
 put("sources/"+t.module.split(".").pop()+".lean.txt",x.source.content);put("sources/ImportedAudit"+(i+1)+".lean.txt",x.audit.content);put(t.original_source_review.local_file,x.peer.content);
}
C("both providers retain Foundation only",targets.slice(0,2).every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
C("consumer retains topological provider imports",eq(targets[2].imports,targets.slice(0,2).map(t=>t.module)));
C("exact fixed counts",I.identity.fixed_modules===3&&I.identity.full_endpoints===3&&I.identity.native_stages===9&&I.identity.old_modules===6&&I.identity.old_members===111&&I.identity.accepted_exclusions===39);
const accepted=clone(baseLineage.known_accepted_targets_excluded);
C("all39 accepted excluded",accepted.length===39&&new Set(accepted).size===39&&!targets.some(t=>accepted.includes(t.module)));
C("all39 exclusions preserved as measured",result.accepted.length===0&&accepted.length===I.identity.accepted_exclusions);
const scope=clone(baseScope);scope.status="UNFROZEN";scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;scope.targets=targets;
C("unfrozen without inherited approval",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
C("old imports work and limits unchanged",scope.old_module_count===6&&scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&!scope.canonical_verifier_invoked&&eq(scope.pending119_dependencies,[]));
put("scope.json",json(scope));put("PROJECT_CLOSURE.json",B["PROJECT_CLOSURE.json"].content);put("FULL_TYPE_INVENTORY.json",B["FULL_TYPE_INVENTORY.json"].content);put("SOURCE_API_BINDINGS.json",json(sourceBindings));
const descriptor=H(canonical(targets)).sha256,oldDescriptor=H(canonical(baseScope.targets)).sha256,oldController=B["prepare_affine_nine_consumers_gate.py"].content;
C("baseline descriptor actually matches",oldController.includes('TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"')&&oldDescriptor===baseContract.target_descriptor_sha256);
const before='TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"',after='TARGET_DESCRIPTOR_SHA="'+descriptor+'"';
C("unique descriptor substitution",oldController.split(before).length===2&&before!==after);
const controller=oldController.replace(before,after);
C("whole controller inverse",controller.replace(after,before)===oldController);
const workflow=B["research-serotine95-affine-nine-consumers.yml.txt"].content;
put("prepare_affine_nine_consumers_gate.py",controller);put("research-serotine95-affine-nine-consumers.yml.txt",workflow);
const oldRegions=pythonRegions(oldController),newRegions=pythonRegions(controller);
C("all35 controller regions",oldRegions.length===35&&newRegions.length===35&&eq(oldRegions.map(x=>[x.name,x.kind]),newRegions.map(x=>[x.name,x.kind])));
const regions=oldRegions.map((r,i)=>{C("unchanged complete routine "+r.name,r.body===newRegions[i].body);return{name:r.name,kind:r.kind,before:H(r.body),after:H(newRegions[i].body),unchanged:true};});
const nestedNames=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"];
C("all32 whole callables unchanged",oldRegions.filter(x=>x.kind==="def"&&!nestedNames.includes(x.name)).length===32);
C("both nested closures unchanged",nestedNames.every(n=>regions.some(x=>x.name===n&&x.unchanged)));
C("strict flags and limits exact",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&controller.includes("CAP=8*1024**3")&&controller.includes("BUDGET=1200"));
C("workflow whole unchanged",workflow===B["research-serotine95-affine-nine-consumers.yml.txt"].content);
const counts={new_modules:3,new_endpoints:3,new_stages:9,old_imports:6};
const delta={schema:"p196-three-ten-decide-retry-control-delta-v1",baseline:{core:I.identity.baseline_core,final:I.identity.baseline_final,actual_failed_activation:result.identity.head,genuine_independent:pin(I.baseline_peer),genuine_root:pin(I.baseline_root)},controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...H(controller)},patches:[{reason:"Current repaired paired source and genuine review descriptor only",before,after}],complete_before:oldController,complete_after:controller,full_forward_exact:true,full_inverse_exact:true},workflow:{before:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:{path:P+"/research-serotine95-affine-nine-consumers.yml.txt",...H(workflow)},patches:[],full_forward_exact:true,full_inverse_exact:true},restorer:{unchanged:true,binding:pin(B["restore_original_members.py"])},counts,source_edits_by_preparer:false};
put("CONTROL_DELTA.json",json(delta));
put("FUNCTION_BINDINGS.json",json({schema:"p196-three-ten-decide-retry-function-bindings-v1",controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...H(controller)},regions},callables:32,unchanged_callables:32,nested_closures:2,all_nested_closures_unchanged:true,restorer_unchanged:true}));
put("RESTORATION_DELTA.json",json({schema:"p196-three-ten-decide-retry-restoration-delta-v1",baseline_core:I.identity.baseline_core,current_restorer:pin(B["restore_original_members.py"]),substitutions:[],whole_source_unchanged:true,all_six_original_bindings_unchanged:true,grafts_unchanged:111,new_intake:0,new_old_native_calls:0}));
const contract=clone(baseContract);contract.reviewed_commit=null;contract.source_snapshot=null;contract.target_descriptor_sha256=descriptor;
for(const [role,name] of Object.entries(roles)){const text=files[name]??B[name].content;contract.roles[role]={path:P+"/"+name,...H(text)};}
C("standard exact eight role contract",Object.keys(contract.roles).length===8&&contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===3&&contract.new_endpoint_count===3&&contract.new_native_stages===9&&contract.old_module_count===6);
C("seven control roles identical",Object.entries(contract.roles).filter(([k])=>k!=="controller").every(([k,v])=>eq(v,baseContract.roles[k])));
put("CONTROL_REVIEW_CONTRACT.json",json(contract));
const lineage={schema:"p196-three-ten-decide-retry-native-lineage-v1",prior:{...pin(I.failure.result),identity:result.identity,status:result.status,checks_passed:75,checks_failed:0,partition:result.partition,accepted_module_count:0,accepted_endpoint_count:0,full_cohort_native_acceptance:false},saved_diagnostics:pin(I.failure.errors),failed_stage_axiom_diagnostics:result.failed_stage_axiom_diagnostics,known_accepted_targets_excluded:accepted,successor:{modules:targets.map(t=>t.module),counts,source_pairs:targets.map(t=>({module:t.module,source:t.source_origin_commit,audit:t.audit_origin_commit})),native_status:"UNATTEMPTED_CURRENT_COHORT"},accepted_proof_reexecutions:0,original_requests:0,native_actions:0};
put("NATIVE_ATTEMPT_LINEAGE.json",json(lineage));
put("BASELINE_BINDINGS.json",json({schema:"p196-three-ten-decide-retry-baseline-v1",genuine_control:pin(I.baseline_peer),genuine_root_control:pin(I.baseline_root),reviewed_core:I.identity.baseline_core,documentary_final:I.identity.baseline_final,actual_base:I.identity.inactive_base,actual_base_tree:I.identity.inactive_tree,actual_base_equalities:I.baseline_current_equalities,original_member_subtree_unchanged:I.original_member_subtree.inactive.sha,unchanged_grafts:111,baseline_native_outcome:lineage.prior,saved_original_failure:pin(I.failure.result),current_source_reviews:3,acceptance_count_is_measured_not_predicted:true}));
const graph=Object.fromEntries(I.ancestry_metadata.map(x=>[x.sha,x.parents.map(y=>y.sha)]));
function path(start,goal,seen=new Set()){if(start===goal)return[start];if(seen.has(start))return null;seen.add(start);for(const p of graph[start]||[]){const q=path(p,goal,seen);if(q)return[start,...q];}return null;}
const inherited=[I.identity.baseline_core,I.identity.baseline_final,I.baseline_peer.commit,"7055b5322862cc7c2dd6c78986a49d565dfd8463","62f8f688e1d0a423abc957ad3b3fdda1ce951586","911f86e960d5cf6cf68be9d6833bd0a14c49fca0"],paths=[];
for(const s of inherited){const q=path(I.identity.inactive_base,s);C("actual inherited ancestry "+s,!!q);paths.push({ancestor:s,path:q});}
const currentPath=path(I.identity.new_source_peer_final,I.current_source_triples[0].source.commit);C("current repair report/source actual ancestry",!!currentPath);
C("two exact planned parents",I.planned_publication.primary_parent===I.identity.inactive_base&&eq(I.planned_publication.additional_parent_shas,[I.identity.new_source_peer_final]));
const requiredFinals=[I.identity.new_source_peer_final,"62f8f688e1d0a423abc957ad3b3fdda1ce951586","911f86e960d5cf6cf68be9d6833bd0a14c49fca0"];
const reach={schema:"p196-three-ten-decide-retry-reachability-v1",measured_prior_unadvertised_report_failure_preserved:true,baseline_publication_amendment_preserved_in_inputs:true,planned_core_parents:[I.identity.inactive_base,I.identity.new_source_peer_final],inherited_actual_paths:paths,current_repair_source_path:currentPath,required_current_source_review_finals:requiredFinals,current_control_review_commits_pending:true,activation_policy:"Both actual current control-review finals and all selected source/report commits must be reachable from eventual activation. Root alone freezes the current expected head after both genuine control reviews. No preflight fetch may rely on an unadvertised commit.",actual_current_control_reviews:{root:null,independent:null},source_and_control_edits_after_core:false,ref_actions:0};
put("REACHABILITY_REQUIREMENTS.json",json(reach));
const readiness={schema:"p196-three-ten-decide-retry-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:descriptor,source_review_count:3,complete_public_type_count:3,old_original_imports:6,old_original_grafts:111,measured_accepted_targets_excluded:39,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0,required_source_review_ancestors:requiredFinals,current_control_reviews_must_be_activation_ancestors:true};
put("READINESS.json",json(readiness));
put("REPAIR_SOURCE_BINDINGS.json",json({schema:"p196-three-ten-decide-retry-current-repair-v1",source_pair:I.current_source_triples[0].source.commit,source:pin(I.current_source_triples[0].source),audit:pin(I.current_source_triples[0].audit),genuine_review:pin(I.current_source_triples[0].peer),genuine_review_final:I.identity.new_source_peer_final,complete_author_delta:JSON.parse(I.repair_delta.content),current_provider_API_unchanged:true,unchanged_consumer_source:I.current_source_triples[2].source.commit,consumer_uses_exact_same_public_type:true,source_edits_by_preparer:0}));
const baseDir="three-ten-decide-retry-baseline/";
for(const [name,r] of Object.entries(B))put(baseDir+name,r.content);
put(baseDir+"COMBINED_CONTROL_REVIEW.json",I.baseline_peer.content);put(baseDir+"ROOT_CONTROL_REVIEW.json",I.baseline_root.content);put(baseDir+"ORIGINAL_RESULT.json",I.failure.result.content);put(baseDir+"LEAN_ERRORS.txt",I.failure.errors.content);put(baseDir+"EXECUTED_SCOPE.json",I.executed_scope.content);
put(baseDir+"PRIOR_PUBLICATION_ANCESTRY_AMENDMENT.json",json(I.prior_publication_ancestry_amendment));
put("CHECKPOINT.md","# Minimal THREE retry after measured redundant tactics\n\nThe fixed order remains TenFourFive, NineFourteenZero, then the direct nonzero-growing consumer: three modules, three complete public endpoints, nine native stages. Only TenFourFive's exact paired source/audit origin and genuine source-review binding change. Its repair removes four redundant `decide` lines; the full public interface and audit are unchanged. The other two complete source/audit/review triples are unchanged.\n\nThe saved original run 52015548580 failed only the first strict compile. It accepted no module; the other two targets were unattempted. All 39 previously accepted modules remain excluded. The actual inactive evidence base is `"+I.identity.inactive_base+"`.\n\nThe controller differs from executed core `"+I.identity.baseline_core+"` only in the descriptor checksum. The workflow, all 35 regions, all 32 whole callables, both nested closures and all six existing import restorations / 111 members are exact. This preparation runs no compiler, replay, parser, binary reader, original request, production intake or ref operation.\n\nThe packet is UNFROZEN. Root and Incoming must publish genuine current control reviews; both finals and all selected source reports must be reachable from eventual activation. The repair review final is an explicit planned additional parent; the existing provider/report ancestry is authenticated through the actual retired native head.\n");
const metaNames=["scope.json","CONTROL_REVIEW_CONTRACT.json","SOURCE_API_BINDINGS.json","NATIVE_ATTEMPT_LINEAGE.json","READINESS.json","RESTORATION_DELTA.json","REACHABILITY_REQUIREMENTS.json"];
function leaves(a,b,path=""){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){let out=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)]))out.push(...leaves(a[k],b[k],path+"/"+k));return out;}return[{path,before:a===undefined?{absent:true}:a,after:b===undefined?{absent:true}:b}];}
const frames=metaNames.map(name=>({path:P+"/"+name,before:B[name].content,after:files[name],before_pin:H(B[name].content),after_pin:H(files[name]),changes:leaves(JSON.parse(B[name].content),JSON.parse(files[name]))}));
for(const f of frames)C("complete metadata inverse frame "+f.path,f.before===B[f.path.slice(P.length+1)].content&&f.after===files[f.path.slice(P.length+1)]);
put("METADATA_DELTA.json",json({schema:"p196-three-ten-decide-retry-metadata-delta-v1",baseline_final:I.identity.baseline_final,frames,complete_raw_frames:true,activation_or_approval_inferred:false}));
C("no delegated execution",Object.values(I.operations).every(x=>x===0)&&I.current_controls.root===null&&I.current_controls.independent===null);
return{files,checks,targets,types,scope,contract,descriptor,counts,accepted,delta,regions,reachability:reach,readiness,source_bindings:sourceBindings,operations:I.operations};
}
