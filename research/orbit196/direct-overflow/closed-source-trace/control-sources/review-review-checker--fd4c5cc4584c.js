function(I,F,H,AR){
const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),J=k=>JSON.parse(I[k]),j=k=>JSON.parse(F[k].body);
function blocks(s){const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));}
function delta(name,before,after,edits){let cur=before;const hist=[];
for(let i=0;i<edits.length;i++){const e=edits[i],pos=[];let at=0;while((at=cur.indexOf(e.before,at))!==-1){pos.push(at);at+=e.before.length;}ok(name+":count:"+i,pos.length===e.count);hist.push({...e,pos});for(let k=pos.length-1;k>=0;k--)cur=cur.slice(0,pos[k])+e.after+cur.slice(pos[k]+e.before.length);}
ok(name+":forward",cur===after);
for(let i=hist.length-1;i>=0;i--){const e=hist[i];for(let k=e.pos.length-1;k>=0;k--){const at=e.pos[k]+k*(e.after.length-e.before.length);ok(name+":inverse_fragment:"+i+":"+k,cur.slice(at,at+e.after.length)===e.after);cur=cur.slice(0,at)+e.before+cur.slice(at+e.after.length);}}
ok(name+":inverse",cur===before);}
const D=J("newDelta");delta("adapter",I.baseAdapter,I.newAdapter,D.adapter_replacements);
for(const [k,a,b]of [["controller","baseController","newController"],["tests","basePreflight","newTests"],["workflow","baseWorkflow","newWorkflow"]])delta(k,I[a],I[b],D.envelope_replacements[k]);
ok("author271replay",AR.checks===271&&AR.failed===0);
for(const[k,v]of Object.entries(F))ok("pin:"+k,eq(H.pin(v.body),v.pin));
for(const[k,v]of Object.entries({Adapter:"newAdapter",Preflight:"newTests",Finalizer:"baseFinalizer",CurrentPlan:"newMathPlan",PeerBinding:"newSourcePeer",TargetSpec:"newTarget"}))ok("unchanged:"+k,F[k].body===I[v]);
let g=j("Guard"),og=J("newGuard");ok("guard_selected",g.status==="ROOT_FROZEN_ONE_NATIVE_ENTRY"&&g.execution_authorized===true);g.status=og.status;g.execution_authorized=og.execution_authorized;ok("guard_only_disclosed",eq(g,og));
let c=j("Config"),oc=J("newConfig");ok("config_selected",c.status==="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON"&&c.execution_authorized===true&&eq(c.fresh_authority.pin,F.Guard.pin)&&eq(c.adapter_pin,F.Adapter.pin));c.status=oc.status;c.execution_authorized=oc.execution_authorized;c.fresh_authority.pin=oc.fresh_authority.pin;ok("config_only_disclosed",eq(c,oc));
const M=j("InputMap"),OM=J("newMap");ok("map113unique",M.files.length===113&&new Set(M.files.map(x=>x.path)).size===113);ok("map_selected",M.status==="ROOT_FROZEN_TRACE_COMPLETE113_INPUT_MAP");
for(let i=0;i<M.files.length;i++){const q=OM.files[i];let pin=q.pin;if(pin.git_blob===H.pin(I.newGuard).git_blob)pin=F.Guard.pin;if(pin.git_blob===H.pin(I.newConfig).git_blob)pin=F.Config.pin;ok("map_row:"+i,eq(M.files[i],{...q,pin}));}
let mm=j("InputMap");mm.files=OM.files;mm.status=OM.status;ok("map_only_disclosed",eq(mm,OM));
const P=j("HostedPlan"),OP=J("newPlan");ok("plan_selected",P.status==="ROOT_FROZEN_HOSTEDE44680_COPIED_PROVIDER"&&P.execution.authorized===true&&P.fresh.status==="ROOT_SELECTED_TRACE_COPIED_PROVIDER");
for(const[k,v]of Object.entries({adapter:F.Adapter,config:F.Config,guard:F.Guard,input_map:F.InputMap,finalizer:F.Finalizer}))ok("plan_binding:"+k,eq(P.fresh[k],v.pin));
ok("plan_map",eq(P.fresh.files,M.files));let pp=j("HostedPlan");pp.status=OP.status;pp.execution.authorized=OP.execution.authorized;pp.fresh.status=OP.fresh.status;for(const k of ["config","guard","input_map","files"])pp.fresh[k]=OP.fresh[k];ok("plan_only_disclosed",eq(pp,OP));
const cp="PLAN_PIN="+JSON.stringify(F.HostedPlan.pin),wp="CONTROLLER_PIN="+JSON.stringify(F.Controller.pin);
ok("controller_only_pin",F.Controller.body.split(cp).length===2&&F.Controller.body.replace(cp,"PLAN_PIN=None")===I.newController);
ok("workflow_only_pin",F.Workflow.body.split(wp).length===2&&F.Workflow.body.replace(wp,"CONTROLLER_PIN=None")===I.newWorkflow);
const base="research/checkpoints/root972-hostede44680-once",fixed=[
[base+"/CONTROLLER.py",F.Controller.pin],[base+"/PLAN.json",F.HostedPlan.pin],[base+"/PREFLIGHT.py",F.Preflight.pin],[base+"/PREFLIGHT_ORIGINAL.py",P.preflight.original_pin],[base+"/TRANSPORT_ORIGINAL.py",P.original.transport_controller],[base+"/ENVELOPE_ORIGINAL.py",P.original_envelope],[".github/workflows/research-root972-hostede44680-once.yml",F.Workflow.pin]];
const expected=[...fixed.map(([path,pin])=>({path,pin,mode:"100644"})),...M.files.map(r=>({path:base+"/files/"+r.path,pin:r.pin,mode:"100644"}))],ST=j("StageContract");
ok("stage120unique",ST.stage_files.length===120&&new Set(ST.stage_files.map(x=>x.path)).size===120);
for(let i=0;i<120;i++)ok("stage_row:"+i,eq(ST.stage_files[i],expected[i]));
ok("sole_activation_path",ST.activation_path===base+"/ACTIVATE.json");
const BA=blocks(I.baseAdapter),NA=blocks(I.newAdapter);for(const k of D.unchanged_adapter_blocks)ok("literal_operation:"+k,typeof NA[k]==="string"&&NA[k]===BA[k]);
ok("only_four_changed_adapter_blocks",eq(Object.keys(NA).filter(k=>NA[k]!==BA[k]).sort(),["configuration","copied_provider_inputs","verified_local_provider_inputs","authority"].sort()));
ok("validator_counts_only",NA.verified_local_provider_inputs===I.baseValidator.replaceAll("==[4,8,4]","==[7,14,7]").replace('target["literal_declarations"]==4','target["literal_declarations"]==7'));
const C=j("Config"),G=j("Guard"),MP=j("CurrentPlan"),LP=C.local_verified_provider,R=J("liftReport"),LM=J("liftManifest");
ok("same_provider_spec",eq(LP,P.local_verified_provider)&&eq(LP,M.local_verified_copy_only));
ok("3original_plus24c",Object.keys(MP.providers).length===4&&Object.keys(MP.pending_providers||{}).length===0&&LP.source.git_blob==="24c2d96d2f94ab7010a120ce8f84b99c00ba695d"&&P.fresh.effective_provider_count===4&&P.fresh.fresh_context_files===11);
for(const [role,key]of [["report","liftReport"],["publication_manifest","liftManifest"],["config","liftConfig"],["target","liftTarget"],["plan","liftMathPlan"],["source_consumption","liftConsumption"],["completion","liftCompletion"]])ok("24c_input:"+role,eq(LP.files[role].pin,H.pin(I[key])));
ok("24c_actual_four_gates",R.status==="PASS_LOCAL_ALL_FOUR_GATES"&&R.modules.length===1&&R.modules[0].accepted===true);
ok("24c_object",R.modules[0].compiled_object.sha256===LP.object.sha256&&R.modules[0].compiled_object.bytes===LP.object.bytes&&eq(LM.selected.find(x=>x.role==="accepted_object").original,LP.object));
ok("24c_actual_events",eq([R.modules[0].source_query_count,R.accepted_provider_replays_started,R.modules[0].imported_axiom_query_count,R.modules[0].full_audit_query_count],[7,0,14,7]));
ok("single_target",eq(P.execution.targets,["e44680"])&&P.source_git_blob===H.pin(I.traceSource).git_blob&&P.module==="P196.Direct196Overflow.EighthBoundaryTrace");
ok("source_peer_exact",eq(j("PeerBinding").original_packet,H.pin(I.tracePeer))&&eq(j("PeerBinding").original_report,H.pin(I.tracePeerReport))&&eq(j("PeerBinding").historical_plan,H.pin(I.traceOriginalPlan)));
ok("bounded862_44",G.consumed_count===862&&G.reserved_source_ids.length===44&&G.post_basis_entries.length===7);
ok("target_unconsumed",!G.consumed_source_ids.includes(P.source_git_blob));
ok("actualHigh45_receipts",eq(G.post_basis_entries[6].pin,H.pin(I.high45Consumption))&&eq(C.additional_actual_entries[3].consumption.pin,H.pin(I.high45Consumption))&&eq(C.additional_actual_entries[3].completion.pin,H.pin(I.high45Completion)));
ok("four_gates_events",eq(P.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(P.execution.query_events,[6,0,12,6]));
ok("mandatory14_plus8",P.preflight.original_test_count===14&&P.preflight.test_count===8&&P.preflight.required_before_artifact_acquisition===true&&P.preflight.python_status.startsWith("NOT_RUN"));
ok("no_auto_retry",P.execution.automatic_retry===false&&P.execution.automatic_target_iteration===false&&C.automatic_target_iteration===false&&G.automatic_reentry_allowed===false);
ok("original_limits",eq(P.execution.limits,J("basePlan").execution.limits)&&P.execution.runner_budget_seconds===750&&P.execution.finalization_reserve_seconds===30&&P.execution.envelope_run_timeout_seconds===900);
ok("original_runtime_checker",eq(C.toolchain,J("baseConfig").toolchain)&&C.checker_root===J("baseConfig").checker_root);
ok("original_archive",eq(P.original_artifact,J("basePlan").original_artifact)&&eq(P.hydration_limits,J("basePlan").hydration_limits));
ok("read_only_workflow",F.Workflow.body.includes("contents: read")&&F.Workflow.body.includes("actions: read")&&!F.Workflow.body.includes("contents: write"));
ok("eight_test_functions",([...F.Preflight.body.matchAll(/^    def test_\d\d_\w+\(/gm)]).length===8);
ok("historical_donor_review_not_current_peer",eq(P.fresh.independent_adapter_peer,H.pin(I.baseControlReview))&&P.fresh.adapter_peer_scope.includes("not a peer of the new Trace"));
return {schema:"p196.trace.root-distinct-frozen-control-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_METADATA":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),details:checks,native_calls:0,python_tests:"NOT_RUN_MANDATORY_HOSTED"};
}
