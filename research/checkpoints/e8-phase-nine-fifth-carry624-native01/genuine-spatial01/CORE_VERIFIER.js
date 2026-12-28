export function verifyFifthNativeCore(input,pinText){
 const checks=[];const check=(name,pass,detail={})=>checks.push({name,pass:Boolean(pass),...detail});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const F=input.files,J=k=>JSON.parse(F[k].text),T=k=>F[k].text,P=k=>F[k].pin;
 const api=J("api"),iv=J("inverse"),plan=J("current_outer"),beforePlan=J("baseline_outer"),pp=J("proof_plan"),packet=input.packet;
 const target="P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",ns="NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound";
 for(const m of packet.members){
  const f=F[m.role];check("full_member_present:"+m.role,Boolean(f)&&f.path===m.path);
  if(!f)continue;check("full_member_pin:"+m.role,eq(pinText(f.text),m.pin));
 }
 check("member_count65",packet.members.length===65&&Object.keys(F).length===65);
 check("fixedROOT149",packet.fixed_parent.commit==="140372f457960cd2412348b3154efc1cf9595280"&&packet.fixed_parent.tree==="14d6952581cbe2271ffe815d95953ef661e574ff");
 function positions(s,x){const a=[];let i=s.indexOf(x);while(i>=0){a.push(i);i=s.indexOf(x,i+x.length);}return a;}
 for(const [kind,oldRole,newRole,ng,nr]of[["wrapper","baseline_wrapper","current_wrapper",3,3],["workflow","baseline_workflow","current_workflow",8,45]]){
  const d=iv[kind];let s=T(oldRole);
  check(kind+":full_before",s===d.complete_before&&eq(P(oldRole),d.before));
  check(kind+":group_count",d.groups.length===ng&&d.group_count===ng);
  check(kind+":region_count",d.groups.reduce((n,g)=>n+g.occurrences,0)===nr&&d.region_count===nr);
  for(let i=0;i<d.groups.length;i++){const g=d.groups[i];
   check(kind+":before_hash:"+i,eq(pinText(s),g.before_full));
   check(kind+":before_positions:"+i,eq(positions(s,g.before),g.before_positions_utf16)&&g.before_positions_utf16.length===g.occurrences);
   s=s.split(g.before).join(g.after);
   check(kind+":after_hash:"+i,eq(pinText(s),g.after_full));
   check(kind+":after_positions:"+i,eq(positions(s,g.after),g.after_positions_utf16)&&g.after_positions_utf16.length===g.occurrences);
  }
  check(kind+":exact_forward",s===T(newRole)&&s===d.complete_after&&eq(pinText(s),d.after));
  for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];s=s.split(g.after).join(g.before);check(kind+":reverse_hash:"+i,eq(pinText(s),g.before_full));}
  check(kind+":exact_reverse",s===T(oldRole));
 }
 const jp=iv.outer_plan;check("json:full_texts",jp.complete_before===T("baseline_outer")&&jp.complete_after===T("current_outer"));
 check("json:full_pins",eq(jp.baseline,P("baseline_outer"))&&eq(jp.current,P("current_outer")));
 const changed=Object.keys({...beforePlan,...plan}).filter(k=>!eq(beforePlan[k],plan[k])).sort();
 check("json:exact8roots",jp.roots.length===8&&jp.root_count===8&&eq(changed,jp.roots.map(x=>x.key).sort()));
 let forward=JSON.parse(T("baseline_outer")),reverse=JSON.parse(T("current_outer"));
 for(const r of jp.roots){check("json:before_root:"+r.key,eq(forward[r.key],r.before));check("json:after_root:"+r.key,eq(reverse[r.key],r.after));forward[r.key]=r.after;reverse[r.key]=r.before;}
 check("json:exact_forward",eq(forward,plan));check("json:exact_reverse",eq(reverse,beforePlan));
 const roles={wrapper:["baseline_wrapper","current_wrapper"],packer:["current_packer","current_packer"],assembler:["current_assembler","current_assembler"],restore:["current_output_transport","current_output_transport"],diagnostic:["current_diagnostic","current_diagnostic"]};
 function headerEnd(s,start){let quote=null,triple=false,escaped=false,depth=0;for(let i=start;i<s.length;i++){const c=s[i];if(quote){if(escaped){escaped=false;continue;}if(c==="\\"){escaped=true;continue;}if(triple){if(s.slice(i,i+3)===quote.repeat(3)){quote=null;triple=false;i+=2;}}else if(c===quote)quote=null;continue;}if(c==="#" ){const n=s.indexOf("\n",i);if(n<0)break;i=n;continue;}if(c==="'"||c==='"'){quote=c;triple=s.slice(i,i+3)===c.repeat(3);if(triple)i+=2;continue;}if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0)return i+1;}return -1;}
 let total=0,unchanged=0,changedBodies=[];
 for(const g of api.function_API.groups){
  const [oldRole,newRole]=roles[g.file];check("function:source_pins:"+g.file,eq(P(oldRole),g.baseline_source)&&eq(P(newRole),g.current_source));
  const oldStarts=[...T(oldRole).matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],at:m.index}));
  const newStarts=[...T(newRole).matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],at:m.index}));
  check("function:complete_names:"+g.file,eq(oldStarts.map(x=>x.name),g.definitions.map(d=>d.name))&&eq(newStarts.map(x=>x.name),g.definitions.map(d=>d.name))&&g.definition_count===g.definitions.length);
  for(let i=0;i<g.definitions.length;i++){const d=g.definitions[i];total++;const same=d.baseline.text===d.current.text;if(same)unchanged++;else changedBodies.push(g.file+"."+d.name);
   check("function:unchanged_flag:"+g.file+"."+d.name,d.whole_bytes_unchanged===same&&d.header_unchanged===(d.baseline.header===d.current.header));
   for(const [side,role,starts]of[["baseline",oldRole,oldStarts],["current",newRole,newStarts]]){
    const x=d[side],s=T(role),tag=side+":"+g.file+"."+d.name,st=starts[i],end=i+1<starts.length?starts[i+1].at:s.length;
    check("function:start:"+tag,x.start_utf16===st.at&&x.name===st.name);
    check("function:end:"+tag,x.end_utf16===end&&x.end_utf16>x.start_utf16);
    check("function:full_slice:"+tag,s.slice(x.start_utf16,x.end_utf16)===x.text);
    check("function:body_pin:"+tag,eq(pinText(x.text),x.pin));
    const he=headerEnd(s,st.at);check("function:header_end:"+tag,x.header_end_utf16===he&&he<=x.end_utf16);
    check("function:header_text:"+tag,s.slice(st.at,he)===x.header&&/^def [A-Za-z_]\w*\(/.test(x.header));
   }
  }
 }
 check("function:65complete64unchanged",total===65&&unchanged===64&&eq(changedBodies,["wrapper.common"]));
 check("function:API_counts",api.function_API.count===65&&api.function_API.whole_unchanged===64&&api.function_API.changed===1&&api.function_API.headers_unchanged===true);
 for(const [side,role]of[["baseline","baseline_workflow"],["current","current_workflow"]]){
  const blocks=api.workflow_python_blocks[side];check("workflow:three_python_blocks:"+side,blocks.length===3);
  for(let i=0;i<blocks.length;i++){const b=blocks[i];check("workflow:complete_python_slice:"+side+":"+i,T(role).slice(b.start_utf16,b.end_utf16)===b.text&&eq(pinText(b.text),b.pin));}
 }
 for(const h of iv.helpers_wholly_unchanged){const role=roles[h.role]?.[1];check("helper:full_unchanged:"+h.role,role&&eq(P(role),h.current)&&eq(h.baseline,h.current)&&h.whole_bytes_unchanged===true);}
 check("outer:fixed_ready",plan.binding_status==="FROZEN_READY"&&plan.schema==="e8-hosted-native-fixed-carry624-phase-nine-fifth-wrapper-plan-v1");
 check("outer:repository",plan.repository==="taco-jpg/p196-algorithm");
 check("outer:branch_workflow",plan.branch==="research/e8-hosted-phase-nine-fifth-carry624-01"&&plan.workflow_path===".github/workflows/research-e8-hosted-phase-nine-fifth-carry624-01.yml");
 check("outer:wrapper_pin",plan.wrapper.sha256===P("current_wrapper").sha256&&plan.wrapper.bytes===P("current_wrapper").bytes&&plan.wrapper.path===F.current_wrapper.path);
 check("outer:single_target_two_endpoints",plan.proof.target_count===1&&eq(plan.proof.target_order,[target])&&plan.proof.endpoint_count===2&&eq(plan.proof.endpoint_counts,[2]));
 check("descriptor:one_target",J("source_descriptor").targets.length===1&&eq(J("source_descriptor").target_order,[target])&&eq(J("source_contract").target_descriptor,J("source_descriptor").targets[0]));
 check("source:one_target",eq(pp.target_order,[target])&&eq(Object.keys(pp.modules),[target])&&pp.target_counts.modules===1&&pp.target_counts.printed_endpoints===2&&pp.target_counts.new_endpoints===2);
 const md=pp.modules[target],sd=J("source_descriptor").targets[0],src=T("source"),con=J("source_contract"),fr=J("source_freeze"),ad=J("source_root_admission");
 check("source:exact_root_binding",P("source_root_admission").git_blob==="2e79bc5cb414e1aa88f0c8a698205a1764a74471"&&eq(plan.scope.source_root_binding,P("source_root_admission")));
 check("source:root_exact_source",eq(ad.source,P("source"))&&con.source.git_blob===P("source").git_blob);
 check("source:root_exact_proofplan",eq(ad.source_plan,P("proof_plan"))&&plan.proof.plan_sha256===P("proof_plan").sha256&&plan.proof.plan_bytes===P("proof_plan").bytes);
 check("source:root_exact_freeze",eq(ad.freeze,fr)&&eq(con.freeze,P("source_freeze")));
 check("source:local_tuple_only",plan.proof.source_commit===fr.source_commit&&plan.proof.source_tree===fr.source_tree&&fr.source_commit==="dfbde4f74a3c979766453152b9ec004e8f618ca8"&&fr.source_tree==="2f1ab0d5567cb6730d991b10cd32bd224b36852d");
 check("source:bundle_exact",plan.proof.source_bundle.sha256===fr.bundle.sha256&&plan.proof.source_bundle.bytes===fr.bundle.bytes&&ad.bundle.git_blob==="dcbf22cbf787e744aa61e5fe0d833692249f689a"&&ad.bundle.sha256===fr.bundle.sha256);
 check("source:BASE",fr.bundle_base===plan.proof.base_commit&&plan.proof.base_commit==="d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 check("source:exact_descriptor",md.sha256===P("source").sha256&&md.bytes===P("source").bytes&&md.path===sd.path&&eq(md.endpoints,sd.endpoints)&&eq(md.imports,sd.imports)&&eq(md.options,sd.options));
 const prints=[...src.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 check("source:exact_two_prints",eq(prints,sd.print_order)&&md.endpoints.length===2&&md.endpoints.every((e,i)=>e===ns+"."+prints[i]));
 check("source:one_import",eq([...src.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"]));
 check("source:strict_raw_preflight",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src));
 check("source:exact_options",eq(src.split("\n").filter(l=>l.startsWith("set_option ")),md.options));
 for(let i=0;i<sd.intended_types.length;i++){const t=sd.intended_types[i],pub=api.complete_public_types[i];check("source:type_header:"+i,src.slice(t.start_utf16,t.start_utf16+t.source_header.length)===t.source_header&&t.source_header===pub.header&&eq(pinText(pub.header),pub.pin));check("source:full_type:"+i,t.source_header.replace(/\s*:=\s*$/,"")===t.statement&&eq(pinText(t.statement),t.statement_pin)&&t.endpoint===md.endpoints[i]);}
 const map=J("input_map"),req=J("current_required104"),oldReq=J("required104_historical"),names=Object.keys(req.records).sort();
 check("input:one624_map",Object.keys(map).length===624&&plan.accepted_input.pairs===624&&eq(plan.accepted_input,pp.native_input)&&eq(fr.actual_input,pp.native_input));
 check("input:exact_contract",{...plan.accepted_input}.modules_sha256===P("input_map").sha256&&plan.accepted_input.source_plan_sha256===P("input_plan").sha256&&plan.accepted_input.intake_receipt_sha256===P("input_receipt").sha256);
 check("input:104_records",names.length===104&&req.count===104&&req.original_record_count===102&&req.accepted_tail_count===1&&req.accepted_carry_count===1);
 check("input:target_unaccepted",!Object.hasOwn(map,target)&&!Object.hasOwn(req.records,target));
 const seen=new Set();const visit=n=>{if(!n.startsWith("P196."))return;if(seen.has(n))return;seen.add(n);const r=map[n];if(!r)return;for(const k of r.imports)visit(k);};for(const n of md.imports)visit(n);
 check("input:exact_transitive_closure",eq([...seen].sort(),names)&&eq(req.per_target[target],names)&&eq(plan.scope.required_project_dependency_names,names));
 check("input:old_historical_container_preserved",eq(oldReq.records,req.records)&&req.historical_container_unchanged===true);
 for(const n of names){const r=req.records[n],base=map[n];check("input:full_record:"+n,eq(r,base));check("input:imports:"+n,Array.isArray(r.imports)&&r.imports.every(x=>!x.startsWith("P196.")||names.includes(x)));check("input:source_object_identity:"+n,typeof r.source==="string"&&typeof r.object==="string"&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256));check("input:provenance_preserved:"+n,eq(r.provenance,base.provenance));}
 check("input:no_same_cohort",eq(plan.scope.same_cohort_edges,[])&&eq(plan.scope.required_pending_predecessors[target],[])&&eq(req.pending_same_cohort,[]));
 check("input:no_reproof",api.gate.accepted_sources_compile_count===0&&api.gate.accepted_objects_replay_count===0&&plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_objects_replayed===false);
 check("limits:whole_unchanged",eq(plan.limits,beforePlan.limits)&&eq(plan.runtime_artifact,beforePlan.runtime_artifact));
 check("limits:proof_exact",eq(pp.limits,{cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true}));
 check("gate:exact_source_and_utility",P("gate").sha256===plan.proof.controller_sha256&&P("utility").sha256===plan.proof.utility_sha256&&pp.runner_sha256===P("gate").sha256&&pp.utility_sha256===P("utility").sha256);
 check("validator:current",pp.intake_sha256===P("input_validator").sha256&&plan.proof.intake_sha256===P("input_validator").sha256);
 check("validator:legacy127_unchanged",pp.legacy_intake_path===J("baseline_source_plan").legacy_intake_path&&pp.legacy_intake_sha256===J("baseline_source_plan").legacy_intake_sha256&&pp.legacy_intake_path===J("input_plan").legacy_intake_path&&pp.legacy_intake_sha256===J("input_plan").legacy_intake_sha256);
 const history=pp.support_files.filter(b=>b.path==="research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py");
 check("validator:mandatory_adjacent_c458",history.length===1&&history[0].sha256===P("historical_validator").sha256&&history[0].bytes===P("historical_validator").bytes&&T("input_validator").includes('HISTORICAL_AFTER622_SHA = "'+P("historical_validator").sha256+'"')&&T("input_validator").includes("assert sha(path) == HISTORICAL_AFTER622_SHA"));
 check("gate:axioms_not_type_print",api.gate.imported_audit_type_print===false&&api.gate.exact_types_separately_bound===true&&api.gate.imported_endpoint_axiom_audit===true);
 check("workflow:plan_sha",T("current_workflow").includes("WRAPPER_PLAN_SHA256: '"+P("current_outer").sha256+"'"));
 check("workflow:permissions",T("current_workflow").includes("permissions:\n  contents: read\n  actions: read\n")&&!/workflow_dispatch:/.test(T("current_workflow")));
 check("workflow:readonly_checkout",T("current_workflow").includes("persist-credentials: false"));
 check("workflow:serial_exclusive",T("current_workflow").includes("cancel-in-progress: false")&&!/strategy:\s*\n\s*matrix:/.test(T("current_workflow")));
 check("wrapper:attempt_guards",T("current_wrapper").includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&T("current_wrapper").includes('{str(x["id"]) for x in runs["workflow_runs"]} == {ctx["run_id"]}'));
 check("wrapper:failure_preservation",T("current_wrapper").includes('passed = passed and master["status"] == "passed" and master["completed_targets"] == proof["target_order"]')&&T("current_workflow").includes("if: always() && steps.restore.outcome == 'success' && steps.gate.outcome != 'skipped'"));
 check("workflow:four_final_successes",["GATE","PACKAGE","ARCHIVE","RECEIPT"].every(k=>T("current_workflow").includes('test "$'+k+'_OUTCOME" = success')));
 check("result:unknown",packet.pending.native_result===null&&plan.scope.actual_native_result===null&&packet.pending.compiled_or_accepted_current_target===false);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"e8-phase-nine-fifth-native01-genuine-core-checks-v1",status:failed.length?"FAIL_REVIEW_CHECKS":"PASS_SOURCE_CONTROL_CHECKS_PENDING_WHOLE",checks,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,candidate_whole:"PENDING",actual_native_result:null,originals:0,opaque_reads:0,local_gets:0,compiler:0,replay:0,runtime:0,refs:0};
}
