function verifyLeftNative01(){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),b=load("LeftNative01LibraryBodies"),p=load("LeftNative01Packet"),plan=load("LeftNative01Plan"),base=load("LeftNative01BaselinePlan"),iv=load("LeftNative01Inverses"),api=load("LeftNative01API"),sourcePlan=JSON.parse(b["actual_source/SOURCE_PLAN.json"]),actual=load("LeftSourceCollector01RootAcceptance").actual,checks=[];
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),copy=x=>JSON.parse(JSON.stringify(x)),ser=x=>JSON.stringify(x,null,2)+"\n";
function ck(name,ok){checks.push({name,ok:!!ok});if(!ok){store("LeftNative01RootControlPartial",checks);throw Error(name);}}
function pin(name,t,q){ck(name,eq(G.textPin(t),{git_blob:q.git_blob,sha256:q.sha256,bytes:q.bytes}));}
for(const f of p.files)pin("Whole bound packet file "+f.path,b[f.path],f);
ck("Actual failed native baseline bound",iv.baseline_execution.head==="bd4d9b6d826987b2fbee441a238a6ebcec210543"&&iv.baseline_execution.conclusion==="failure"&&iv.baseline_execution.proof_failure==="OOM");
ck("Actual baseline plan retained",b["baseline/WRAPPER_PLAN.json"]===load("SecondNative01LibraryBodies")["source/wrapper_plan.json"]);
ck("Genuine original source custody retained",b["actual_source/ROOT_CUSTODY.json"]===load("LeftSourceCollector01RootAcceptanceText"));
ck("Genuine original source binding checks retained",G.textPin(b["actual_source/ROOT_BINDING_CHECKS.json"]).git_blob===load("LeftSourceCollector01OriginalBindingVerificationPin").git_blob);
let j=copy(base),w=b["baseline/workflow.yml"];
function parentAt(obj,path){let q=obj;for(const k of path.slice(0,-1)){ck("JSON ancestor "+path.join("/")+" "+k,!!q&&Object.hasOwn(q,k));q=q[k];}return q;}
function planStep(g,reverse,label){ck(label+" whole precondition digest",H.sha256(ser(j))===(reverse?g.after_sha256:g.before_sha256));const q=parentAt(j,g.path),k=g.path.at(-1);
if(!reverse){if(g.op==="add"){ck(label+" absent new key",!Object.hasOwn(q,k));q[k]=copy(g.new_value);}else{ck(label+" exact old value",Object.hasOwn(q,k)&&eq(q[k],g.old_value));if(g.op==="set")q[k]=copy(g.new_value);else if(g.op==="remove")delete q[k];else throw Error("Unknown JSON op");}}
else if(g.op==="remove"){ck(label+" removed key remains absent",!Object.hasOwn(q,k));const entries=Object.entries(q);entries.splice(g.old_key_index,0,[k,copy(g.old_value)]);for(const n of Object.keys(q))delete q[n];Object.assign(q,Object.fromEntries(entries));}
else {ck(label+" exact new value",Object.hasOwn(q,k)&&eq(q[k],g.new_value));if(g.op==="add")delete q[k];else q[k]=copy(g.old_value);}
ck(label+" whole postcondition digest",H.sha256(ser(j))===(reverse?g.before_sha256:g.after_sha256));}
const stages=[{json:iv.plan_static_groups,wf:iv.workflow_static_groups,expectedPlan:b["history/unbound/wrapper_plan.json"],expectedWF:b["history/unbound/workflow.yml"]},{json:iv.plan_actual_binding_groups,wf:iv.workflow_actual_binding_groups,expectedPlan:b["source/wrapper_plan.json"],expectedWF:b["source/workflow.yml"]}];
const starts=[];
for(let i=0;i<stages.length;i++){const s=stages[i];starts.push({j:ser(j),w});for(let n=0;n<s.json.length;n++)planStep(s.json[n],false,"stage"+i+" json"+n);
for(let n=0;n<s.wf.length;n++){const g=s.wf[n],count=g.occurrences??g.count;ck("workflow pre-digest "+i+"/"+n,H.sha256(w)===g.before_sha256);const pos=[];let at=0;while((at=w.indexOf(g.old,at))>=0){pos.push(at);at+=g.old.length;}ck("workflow exact count "+i+"/"+n,pos.length===count);if(g.before_positions)ck("workflow exact positions "+i+"/"+n,eq(pos,g.before_positions));w=w.split(g.old).join(g.new);ck("workflow post-digest "+i+"/"+n,H.sha256(w)===g.after_sha256);}
ck("stage whole forward JSON bytes "+i,ser(j)===s.expectedPlan);ck("stage whole forward workflow bytes "+i,w===s.expectedWF);}
for(let i=stages.length-1;i>=0;i--){const s=stages[i];for(let n=s.wf.length-1;n>=0;n--){const g=s.wf[n],count=g.occurrences??g.count;ck("workflow inverse pre-digest "+i+"/"+n,H.sha256(w)===g.after_sha256);ck("workflow inverse exact count "+i+"/"+n,w.split(g.new).length-1===count);w=w.split(g.new).join(g.old);ck("workflow inverse post-digest "+i+"/"+n,H.sha256(w)===g.before_sha256);}for(let n=s.json.length-1;n>=0;n--)planStep(s.json[n],true,"stage"+i+" inverse"+n);ck("stage whole inverse JSON bytes "+i,ser(j)===starts[i].j);ck("stage whole inverse workflow bytes "+i,w===starts[i].w);}
ck("56 JSON and8 workflow complete inverses",iv.plan_static_groups.length+iv.plan_actual_binding_groups.length===56&&iv.workflow_static_groups.length+iv.workflow_actual_binding_groups.length===8);
const helpers={wrapper:"source/hosted_scalar_moving622_wrapper.py",packer:"source/package_scalar_moving622_native_results.py",transport:"source/intake_scalar_moving622_delta_transport.py",reassembler:"source/reassemble_fixed622_original_member.py",diagnostic:"source/display_original_failed_target_logs.py"};
ck("Five generic helper pins unchanged",eq(p.controls.unchanged_helpers,load("SecondNative01Packet").controls.unchanged_helpers));
for(const[name,path]of Object.entries(helpers)){pin("Full unchanged helper "+name,b[path],p.controls.unchanged_helpers[name]);ck("Exact earlier reviewed generic helper "+name,b[path]===load("SecondNative01LibraryBodies")[path]);}
ck("65 generic function spans",api.unchanged_function_spans.length===65);
for(const x of api.unchanged_function_spans)pin("Actual unchanged function "+x.helper+"."+x.function,b[helpers[x.helper]].slice(x.start_char,x.end_char),x.exact_span_pin);
for(const key of ["accepted_input","limits","runtime_artifact","intake_transport"])ck("Unchanged exact baseline "+key,eq(plan[key],base[key]));
ck("Actual source commit/tree",plan.proof.source_commit===actual.actual_source_commit&&plan.proof.source_tree===actual.actual_source_tree);
pin("Full actual frozen source plan",b["actual_source/SOURCE_PLAN.json"],actual.plan);
ck("Exact plan role binding",plan.proof.plan_path===actual.plan.source_path&&plan.proof.plan_sha256===actual.plan.sha256&&plan.proof.plan_bytes===actual.plan.bytes);
ck("Exact actual original bundle",eq(plan.proof.source_bundle,{path:actual.bundle.original_path,sha256:actual.bundle.sha256,bytes:actual.bundle.bytes})&&plan.proof.base_commit===actual.bundle.base);
ck("Actual root receipt bound",eq(p.root_source_custody.report,load("LeftSourceCollector01RootAcceptancePin")));
ck("One target two endpoints original622",plan.proof.target_count===1&&plan.proof.endpoint_count===2&&eq(plan.proof.endpoint_counts,[2])&&plan.proof.accepted_input_pairs===622);
ck("Exact source target order",eq(plan.proof.target_order,sourcePlan.target_order)&&plan.proof.target_order[0]==="P196.NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction");
const target=sourcePlan.modules[plan.proof.target_order[0]],source=b["sources/P196/NeutralNineCap/EightBulkLeftBoundaryPrefixObstruction.lean"],mathAPI=JSON.parse(b["mathematical_source/SOURCE_API.json"]);
pin("Exact unchanged mathematical source",source,actual.source);
ck("Actual frozen source module pin",target.sha256===actual.source.sha256&&target.bytes===actual.source.bytes);
ck("Two exact public headers and namespace",mathAPI.public_types.length===2&&source.includes("namespace NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction")&&mathAPI.public_types.every(x=>source.slice(x.start_utf16,x.end_utf16)===x.text)&&eq(mathAPI.public_types.map(x=>x.endpoint),target.endpoints));
ck("Original source staging exact",eq(plan.scope.source_staging,sourcePlan.left_boundary_staging));
ck("All source/control paths aligned",plan.workflow_path===p.intended_workflow&&plan.branch===p.intended_branch&&plan.scope.prepared_source_plan.sha256===plan.proof.plan_sha256);
const deps=JSON.parse(b["input/COMPLETE_ORIGINAL100.json"]).records,map=load("Actual622Map");ck("100 complete accepted records",Object.keys(deps).length===100);for(const[name,r]of Object.entries(deps))ck("Original622 entire dictionary "+name,eq(r,map[name]));
const seen=new Set();function walk(n){if(n==="Std"||n==="Lean.PrivateName")return;if(seen.has(n))return;ck("Accepted dependency "+n,!!map[n]);seen.add(n);for(const k of map[n].imports||[])walk(k);}
for(const n of target.imports)walk(n);ck("Exact recursive minimal100 closure",eq([...seen].sort(),Object.keys(deps).sort()));
ck("No selected accepted target",!map[plan.proof.target_order[0]]);
ck("No same-cohort or external pending imports",eq(plan.scope.source_staging.same_cohort_imports,[])&&eq(plan.scope.source_staging.pending_external_source_dependencies,[]));
ck("No accepted Phase8 switch",!seen.has("P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction")&&plan.accepted_input.pairs===622);
ck("Ready final exact bindings",plan.binding_status==="FROZEN_READY"&&eq(plan.pending_bindings,[]));
ck("No fabricated native output",Object.entries(p.future_native).every(([k,v])=>k==="new_mathematical_acceptance"?v===0:v===null));
ck("Native per-file caps exact",eq(plan.limits.original_proof_stage_limits,{address_space_bytes:8589934592,cpu_affinity_count:1,native_attempt_is_fresh:true,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,threads:1}));
const wf=b["source/workflow.yml"];ck("Workflow bound plan digest",wf.includes("WRAPPER_PLAN_SHA256: '"+p.controls.wrapper_plan.sha256+"'"));ck("Workflow attempt one",wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"));ck("Workflow read-only GitHub permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n"));ck("Workflow exact branch",wf.includes("branches: ["+p.intended_branch+"]"));
ck("Original input and new result roles unchanged",plan.proof.intake_sha256===base.proof.intake_sha256&&plan.scope.required_future_result_intake.sha256===base.scope.required_future_result_intake.sha256);
const sparse=load("LeftNative01CandidateSparseMetadata");ck("78 actual sparse leaves",sparse.length===78&&sparse.every(x=>x.exists&&x.type==="blob"&&x.mode==="100644"));
ck("Entire61-path additive overlay",load("LeftNative01WholeOverlayVerification").files===61&&load("LeftNative01WholeOverlayVerification").checks.every(x=>x.ok));
ck("Full56-payload custody reconstructed",load("LeftNative01LibraryVerification").files===56&&load("LeftNative01LibraryVerification").checks.length===1036);
return{schema:"e8-left-boundary-native01-root-control-verification-v1",status:"PASS_EXACT_SOURCE_CONTROL_AND_CUSTODY_REVIEW_ONLY_UNACTIVATED_UNCOMPILED",checks,scope:p.scope,source:actual.source,actual_source:{commit:actual.actual_source_commit,tree:actual.actual_source_tree,plan:actual.plan,bundle:actual.bundle},root_custody:load("LeftSourceCollector01RootAcceptancePin"),whole_overlay_checks:531,full_author_Library_checks:1036,json_groups:56,workflow_groups:8,generic_helpers:5,generic_function_spans:65,complete_original_records:100,mathematical_compiler_calls:0,new_mathematical_acceptance:0};
}
