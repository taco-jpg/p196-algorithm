function(){
const k="phase11native03_",I=new Function(load("frontier_integrity_source")+";return {textPin,stable,treeHash};")(),cfg=load(k+"config"),p=load(k+"plan"),bp=load(k+"baseline_plan"),sp=load(k+"actual_source_plan"),root=load(k+"actual_root_custody"),b=load(k+"bodies"),records=load(k+"actual_records"),checks=[];
function ck(label,ok,detail){checks.push({label,pass:!!ok,detail});if(!ok)throw Error(label);}
ck("genuine root source custody status",root.schema==="e8-root-phase11-source03-original-custody-v1"&&root.status==="CLOSED_EXACT_ORIGINAL_THREE_SOURCE_FREEZE_NOT_COMPILED",{schema:root.schema,status:root.status});
ck("actual tuple root/plan/freeze agreement",p.proof.source_commit===root.actual_source.source_commit&&p.proof.source_tree===root.actual_source.source_tree&&p.proof.plan_sha256===I.textPin(load(k+"actual_source_plan_raw")).sha256&&p.proof.source_bundle.sha256===b.actual_freeze_receipt.value.bundle.sha256,{source:p.proof.source_commit,plan:p.proof.plan_sha256,bundle:p.proof.source_bundle.sha256});
ck("actual immutable 102-record body unchanged",I.textPin(load(k+"actual_records_raw")).git_blob===bp.scope.complete_original102.git_blob,{pin:load(k+"actual_records_pin")});
const oldRecords=JSON.parse(load("secondnative04_all_payloads").find(x=>x.path==="input/COMPLETE_ORIGINAL102.json").raw).records;
ck("complete record count102",Object.keys(records.records).length===102,{count:Object.keys(records.records).length});
for(const [name,row]of Object.entries(records.records))ck("complete original record "+name,I.stable(row)===I.stable(oldRecords[name]),{record_pin:I.textPin(JSON.stringify(row)),imports:row.imports});
const accepted=new Set(Object.keys(records.records)),targets=sp.target_order,sources={};for(const [role,mod]of [["source04_Lean",targets[0]],["carry05_Lean",targets[1]],["sixth02_Lean",targets[2]]])sources[mod]=b[role];
const closureByTarget={};
for(const [i,name]of targets.entries()){
 const s=sp.modules[name],body=sources[name].raw,imports=[...body.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 ck("full target source "+name,I.textPin(body).sha256===s.sha256&&I.textPin(body).bytes===s.bytes,{pin:sources[name].pin});
 ck("literal imports "+name,I.stable(imports)===I.stable(s.imports),{imports});
 const seen=new Set,internal=new Set;
 function walk(n){if(accepted.has(n)){if(seen.has(n))return;seen.add(n);for(const d of records.records[n].imports.filter(x=>x.startsWith("P196.")))walk(d);}else if(targets.includes(n)){if(targets.indexOf(n)>=i)throw Error("Cohort order "+name+" -> "+n);if(internal.has(n))return;internal.add(n);for(const d of sp.modules[n].imports)walk(d);}else throw Error("Unknown project import "+n);}
 for(const n of imports)if(n.startsWith("P196."))walk(n);
 const names=[...seen].sort();closureByTarget[name]={accepted:names,pending_internal:[...internal].sort()};
 ck("exact recursive 102 closure "+name,I.stable(names)===I.stable([...accepted].sort()),{count:names.length,pending_internal:[...internal].sort()});
 const namespace=[...body.matchAll(/^namespace\s+([^\s]+)/gm)].at(-1)[1],prints=[...body.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(x=>x[1].includes(".")?x[1]:namespace+"."+x[1]);
 ck("exact current printed endpoints "+name,s.endpoints.length===[3,6,1][i]&&I.stable(prints)===I.stable(s.endpoints),{count:s.endpoints.length,endpoints:s.endpoints});
 ck("original options preserved "+name,I.stable(s.options)===I.stable(bp.scope.mathematical_sources[i].options),{options:s.options});
 ck("no target in accepted records "+name,!accepted.has(name),{accepted:false});
}
ck("same-cohort edges exactly preserved",I.stable(sp.scope.same_cohort_imports)===I.stable(bp.scope.source_staging.same_cohort_imports),{edges:sp.scope.same_cohort_imports});
ck("current source04 genuine peer",b.source04_peer.value.status==="PASS_INDEPENDENT_MATHEMATICAL_AND_SOURCE_PEER_UNCOMPILED"&&b.source04_peer.value.source.git_blob===sources[targets[0]].pin.git_blob&&b.source04_peer.value.complete_original_dependency_count===102,{peer:b.source04_peer.pin});
for(const e of b.source04_peer.value.endpoints)ck("genuine preserved public header "+e.name,sources[targets[0]].raw.includes(e.type),{type:e.type});
for(let i=1;i<3;i++)ck("unchanged downstream source "+targets[i],sources[targets[i]].pin.git_blob===bp.scope.mathematical_sources[i].git_blob,{pin:sources[targets[i]].pin});
for(const h of ["wrapper","packer","transport","reassembler","diagnostic"])ck("exact complete helper "+h,I.stable(I.textPin(b["helper_"+h].raw))===I.stable(load(k+"executed_root_review").controls.unchanged_helpers[h]),{pin:b["helper_"+h].pin});
for(const f of load(k+"function_preservation"))ck("exact executed function "+f.helper+"."+f.name,f.unchanged,f);
for(const e of load(k+"baseline_control_API").exact_utility_supplier_excerpts)ck("exact utility API "+e.name,b.utility_source.raw.slice(e.offset_utf16,e.offset_utf16+e.text.length)===e.text,{source:e.source,offset_utf16:e.offset_utf16,text:e.text});
ck("unchanged all native limits",I.stable(p.limits)===I.stable(bp.limits),p.limits);
ck("unchanged original input plan",I.stable(p.accepted_input)===I.stable(bp.accepted_input),p.accepted_input);
ck("unchanged original transport",I.stable(p.intake_transport)===I.stable(bp.intake_transport),p.intake_transport);
ck("unchanged exact runtime",I.stable(p.runtime_artifact)===I.stable(bp.runtime_artifact),p.runtime_artifact);
for(const field of ["compiler_sha256","checker_sha256","checker_source_commit","controller_sha256","utility_sha256","intake_sha256","base_commit","target_count","endpoint_count","endpoint_counts","target_order","accepted_input_pairs"])ck("preserved proof field "+field,I.stable(p.proof[field])===I.stable(bp.proof[field]),p.proof[field]);
ck("source actual native stage limits match",I.stable(p.limits.original_proof_stage_limits)===I.stable(sp.limits),sp.limits);
ck("input/result roles remain separate",p.proof.intake_sha256==="c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231"&&sp.required_result_intake.sha256==="ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",{input:p.proof.intake_sha256,result:sp.required_result_intake.sha256});
const wf=load(k+"workflow_raw"),stepTimes=[...wf.matchAll(/^        timeout-minutes: (\d+)$/gm)].map(x=>+x[1]);
ck("workflow original step budget359",stepTimes.reduce((a,b)=>a+b,0)===359,{steps:stepTimes,sum:359});
ck("workflow job360",wf.includes("    timeout-minutes: 360\n"),{minutes:360});
ck("workflow exact digest",wf.includes("WRAPPER_PLAN_SHA256: '"+load(k+"plan_pin").sha256+"'"),load(k+"plan_pin"));
ck("future native result remains entirely null",Object.values(p.scope.actual_native_result).every(x=>x===null),p.scope.actual_native_result);
ck("pending providers not admitted",p.scope.pending_provider_accepted_input===false&&p.scope.future_accepted_context===null&&p.scope.same_batch_predecessors_require_successful_strict_gates===true,{logical_closure_is_not_accepted_map:true});
ck("all original source records preserved",p.scope.original622_complete_records_and_distinct_forests_preserved&&p.scope.original622_accepted_sources_recompiled===false&&p.scope.original622_accepted_sources_replayed===false,{original622_reused:true});
const inverse={schema:"e8-phase-eleven-carry-sixth03-native-exact-control-inverse-v1",status:"WHOLE_TEXT_FORWARD_AND_REVERSE_EXACT",executed:{head:cfg.executed_head,tree:cfg.executed_tree,run:cfg.executed_run,job:cfg.executed_job,root:load(k+"executed_root_review_pin")},wrapper_plan:{before:load(k+"baseline_plan_pin"),after:load(k+"plan_pin"),groups:load(k+"JSON_groups"),before_key_order:Object.keys(bp),after_key_order:Object.keys(p),forward_exact:true,reverse_byte_exact:true},workflow:{before:load(k+"baseline_workflow_pin"),after:load(k+"workflow_pin"),groups:load(k+"workflow_groups"),forward_exact:true,reverse_byte_exact:true},five_helpers_unchanged:load(k+"executed_root_review").controls.unchanged_helpers,all65_function_spans:load(k+"function_preservation"),new_runtime_logic:0,source_math_changes:0};
const api={...JSON.parse(JSON.stringify(load(k+"baseline_control_API"))),schema:"e8-phase-eleven-carry-sixth03-native-source-api-v1",status:"EXACT_SOURCE04_NATIVE_CONTROL_CONTRACT_UNACTIVATED",exact_source_plan:load(k+"actual_source_plan_pin"),source_files:p.scope.mathematical_sources,native_prefix:"e8-native-scalar-moving622-"+cfg.cohort_id+"-",source_revision_compatibility:sp.phase_eleven_carry_staging.source_revision_compatibility,source_arithmetic_scoping:sp.phase_eleven_carry_staging.source_arithmetic_scoping,current_source04_peer:b.source04_peer.pin,actual_source_custody:load(k+"actual_root_custody_pin"),prior_executed_native02:p.scope.prior_executed_native02,mathematical_peer_reuse:p.scope.mathematical_source_reviews,derived_complete_closure:closureByTarget,source_type_checks:{genuine_source04_public_headers_exact:3,unchanged_Carry05:true,unchanged_Sixth02:true,mathematical_reproofs:0},all_native_result_slots:p.scope.actual_native_result};
const fnDoc={schema:"e8-phase-eleven-carry-sixth03-native-function-bindings-v1",executed_head:cfg.executed_head,executed_tree:cfg.executed_tree,baseline_root:load(k+"executed_root_review_pin"),baseline_function_bindings:b.baseline_function_bindings.pin,helpers:load(k+"executed_root_review").controls.unchanged_helpers,helper_count:5,function_count:65,functions:load(k+"function_preservation"),changed_helper_bytes:0,method:"Exact full executed helper bodies and 65 top-level def-to-next-def/EOF spans; no Python invocation."};
store(k+"static_checks",checks);store(k+"closure_by_target",closureByTarget);store(k+"inverse",inverse);store(k+"source_API",api);store(k+"function_bindings",fnDoc);
return{checks:checks.length,inverseGroups:[inverse.wrapper_plan.groups.length,inverse.workflow.groups.length],functions:65,dependency_counts:Object.fromEntries(Object.entries(closureByTarget).map(([n,v])=>[n,{accepted:v.accepted.length,pending:v.pending_internal.length}]))};
}
