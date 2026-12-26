async function(){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),C=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const p=load("SecondNative01Packet"),plan=load("SecondNative01Plan"),base=load("SecondNative01BaselinePlan"),inv=load("SecondNative01Inverses"),api=load("SecondNative01API"),bodies=load("SecondNative01Bodies"),custody=load("SecondSourceCollector01RootAcceptance"),actual=custody.actual_source,sourcePlanText=load("SecondShiftPrepare01LibraryBodies")["bundle/proof_plan.json"],sourcePlan=JSON.parse(sourcePlanText),map=load("Actual622Map");
 function patch(obj,ch,reverse,label){const parts=ch.path.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let par=obj;for(const k of parts.slice(0,-1)){check(label+" ancestor "+k,par&&Object.hasOwn(par,k));par=par[k];}const k=parts.at(-1),expected=reverse?ch.after:ch.before;
 if(ch.operation==="add"&&!reverse){check(label+" add absent",!Object.hasOwn(par,k));par[k]=C(ch.after);}
 else {check(label+" previous value",eq(par[k],expected));if(ch.operation==="add"&&reverse)delete par[k];else{check(label+" replace operation",ch.operation==="replace");par[k]=C(reverse?ch.before:ch.after);}}}
 let j=C(base),w=load("SecondNative01BaselineWorkflowText");const starts=[];
 for(let i=0;i<inv.stages.length;i++){const s=inv.stages[i];starts.push({j:C(j),w});
 for(let n=0;n<s.json_changes.length;n++)patch(j,s.json_changes[n],false,"stage"+i+" json"+n);
 for(let n=0;n<s.workflow_changes.length;n++){const c=s.workflow_changes[n],pos=[];let at=0;check("nonempty forward "+i+"/"+n,c.before.length>0);while((at=w.indexOf(c.before,at))>=0){pos.push(at);at+=c.before.length;}check("workflow count "+i+"/"+n,pos.length===c.count);if(c.before_positions)check("workflow positions "+i+"/"+n,eq(pos,c.before_positions));for(const at of [...pos].reverse())w=w.slice(0,at)+c.after+w.slice(at+c.before.length);}}
 check("all64 JSON changes equal entire final plan",eq(j,plan));check("all9 workflow groups equal entire final bytes",w===load("SecondNative01WorkflowText"));
 for(let i=inv.stages.length-1;i>=0;i--){const s=inv.stages[i];for(let n=s.workflow_changes.length-1;n>=0;n--){const c=s.workflow_changes[n];let pos=c.after_positions;if(!pos){check("reverse nonempty literal",c.after.length>0);pos=[];let at=0;while((at=w.indexOf(c.after,at))>=0){pos.push(at);at+=c.after.length;}}check("workflow reverse count "+i+"/"+n,pos.length===c.count);for(const at of [...pos].reverse()){check("workflow reverse span "+i+"/"+n,w.slice(at,at+c.after.length)===c.after);w=w.slice(0,at)+c.before+w.slice(at+c.after.length);}}
 for(let n=s.json_changes.length-1;n>=0;n--)patch(j,s.json_changes[n],true,"stage"+i+" inverse"+n);check("stage"+i+" full inverse plan",eq(j,starts[i].j));check("stage"+i+" full inverse workflow",w===starts[i].w);}
 check("full baseline plan reconstructed",eq(j,base));check("full baseline workflow reconstructed",w===load("SecondNative01BaselineWorkflowText"));
 const helperPaths={wrapper:"source/hosted_scalar_moving622_wrapper.py",packer:"source/package_scalar_moving622_native_results.py",transport:"source/intake_scalar_moving622_delta_transport.py",reassembler:"source/reassemble_fixed622_original_member.py",diagnostic:"source/display_original_failed_target_logs.py"};
 check("all five generic helper pins unchanged",eq(p.controls.unchanged_helpers,p.executed_baseline.controls.unchanged_helpers));
 for(const [name,path]of Object.entries(helperPaths))check("complete generic helper "+name,eq(G.textPin(bodies[path]),p.controls.unchanged_helpers[name]));
 check("65 generic function spans",api.unchanged_function_spans.length===65);
 for(const s of api.unchanged_function_spans)check("exact unchanged function "+s.helper+"."+s.function,eq(G.textPin(bodies[helperPaths[s.helper]].slice(s.start_char,s.end_char)),s.exact_span_pin));
 for(const k of ["accepted_input","limits","runtime_artifact","intake_transport"])check("unchanged original "+k,eq(plan[k],base[k]));
 check("actual source custody root",eq(p.root_source_custody.root,load("SecondSourceCollector01RootAcceptancePin")));
 check("actual source commit",plan.proof.source_commit===actual.commit);check("actual source tree",plan.proof.source_tree===actual.tree);check("actual source plan digest",plan.proof.plan_sha256===actual.plan.sha256&&plan.proof.plan_bytes===actual.plan.bytes&&plan.proof.plan_path===actual.plan.path);
 check("full original source plan",eq(G.textPin(sourcePlanText),{git_blob:actual.plan.git_blob,sha256:actual.plan.sha256,bytes:actual.plan.bytes}));
 check("actual bundle identity",eq(plan.proof.source_bundle,{path:actual.bundle.path,sha256:actual.bundle.sha256,bytes:actual.bundle.bytes}));
 check("actual original source receipt pin",p.actual_frozen_source.freeze_receipt.git_blob===actual.freeze_receipt.git_blob);
 check("one target two endpoints",plan.proof.target_count===1&&plan.proof.endpoint_count===2&&eq(plan.proof.endpoint_counts,[2]));
 check("one exact target order",eq(plan.proof.target_order,sourcePlan.target_order)&&plan.proof.target_order[0]==="P196.NeutralNineCap.EightBulkSecondShiftPairRestriction");
 const target=Object.values(sourcePlan.modules)[0];check("source04 actual source",target.sha256===actual.source.sha256&&target.bytes===actual.source.bytes);
 check("four-cell endpoint before pair endpoint",eq(target.endpoints,["NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_four_cell_second_shift_exclusion","NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_second_shift_pair_restriction"]));
 const deps=JSON.parse(bodies["input/COMPLETE_ORIGINAL102.json"]).records;check("102 complete records",Object.keys(deps).length===102);
 for(const [name,r]of Object.entries(deps))check("original622 whole record "+name,eq(r,map[name]));
 const seen=new Set();function walk(name){if(name==="Std"||name==="Lean.PrivateName")return;if(seen.has(name))return;check("accepted recursive dependency "+name,!!map[name]);seen.add(name);for(const dep of map[name].imports||[])walk(dep);}
 for(const name of target.imports)walk(name);check("minimal complete102 recursive closure",eq([...seen].sort(),Object.keys(deps).sort()));
 check("accepted Shifted excluded from target and dependency",!seen.has("P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction")&&!plan.proof.target_order.some(x=>x.includes("ShiftedOuter")));
 check("accepted Phase8 excluded from target and dependency",!seen.has("P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction")&&!plan.proof.target_order.some(x=>x.includes("PhaseEight")));
 check("no same cohort imports",eq(plan.scope.source_staging.same_cohort_imports,[]));check("no pending external source imports",eq(plan.scope.source_staging.pending_external_source_dependencies,[]));
 check("actual input622",plan.proof.accepted_input_pairs===622);check("all native future fields null",Object.keys(p.future_native).length===11&&Object.values(p.future_native).every(x=>x===null));
 check("binding frozen ready",plan.binding_status==="FROZEN_READY"&&eq(plan.pending_bindings,[]));
 check("proof limits exact",eq(plan.limits.original_proof_stage_limits,{address_space_bytes:8589934592,cpu_affinity_count:1,native_attempt_is_fresh:true,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,threads:1}));
 const workflow=load("SecondNative01WorkflowText");check("workflow actual plan digest",workflow.includes("WRAPPER_PLAN_SHA256: '"+load("SecondNative01PlanPin").sha256+"'"));check("workflow attempt one",workflow.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"));check("no write GitHub permissions",workflow.includes("permissions:\n  contents: read\n  actions: read\n"));check("fixed branch",plan.branch===p.intended_branch&&workflow.includes("branches: ["+p.intended_branch+"]"));
 check("original source support roles unchanged",plan.proof.intake_sha256===base.proof.intake_sha256&&plan.scope.required_future_result_intake.sha256===base.scope.required_future_result_intake.sha256);
 check("source staging exact original plan history",eq(plan.scope.source_staging,sourcePlan.second_shift_repair04_staging));
 const sparse=load("SecondNative01SparseMetadata"),paths=load("SecondNative01SparsePaths");check("78 unique sparse paths",paths.length===78&&new Set(paths).size===78&&sparse.length===78);
 for(const x of sparse)check("sparse path exists "+x.path,!!x.sha||!!x.git_blob);
 const out={schema:"e8-second-shift-repair04-native01-independent-root-control-verification-v1",status:"PASS_COMPLETE_EXACT_DERIVATIVE_SOURCE_SCOPE_AND_ACCEPTED_CLOSURE",checks,check_count:checks.length,source_only:true,new_mathematical_acceptance:0,source_plan:actual.plan,actual_source_commit:actual.commit,actual_source_tree:actual.tree,source_bundle:actual.bundle,accepted_dependencies:102,generic_helper_bodies:5,generic_function_spans:65,json_groups:[41,15,8],workflow_groups:[6,2,1],native_scope:{modules:1,endpoints:2},native_future_fields:11};
 store("SecondNative01RootControlVerification",out);return {status:out.status,checks:checks.length,dependencies:102,functions:65,modules:1,endpoints:2};
}
