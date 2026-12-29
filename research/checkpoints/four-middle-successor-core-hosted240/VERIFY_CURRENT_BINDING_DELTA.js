function verify240BindingSuccessor(F,B,S,H){
const rows=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),C=x=>JSON.parse(JSON.stringify(x)),P=H.fingerprint;
const ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const d=JSON.parse(F["EXACT_SOURCE_AUTHORITY_BINDING_DELTA.json"]);
function spans(raw,groups,inverse){for(const g of inverse?[...groups].reverse():groups){const a=inverse?g.after:g.before,b=inverse?g.before:g.after;const n=raw.split(a).length-1;ck((inverse?"inverse ":"forward ")+g.label,n===g.count,{actual:n,expected:g.count});raw=raw.split(a).join(b);}return raw;}
for(const[k,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
ck(k+" current pin",eq(d.current[k],P(F[path])));
ck(k+" frozen preimage pin",eq(d.baseline[k],P(B[path])));
ck(k+" exact whole forward",spans(B[path],d[k+"_groups"],false)===F[path]);
ck(k+" exact whole inverse",spans(F[path],d[k+"_groups"],true)===B[path]);}
ck("narrow executable group counts",d.runner_groups.length===1&&d.workflow_groups.length===1&&d.workflow_groups[0].count===2);
const md=JSON.parse(F["EXACT_METADATA_DELTA.json"]);
function node(o,path){for(const k of path)o=o[k];return o;}
function apply(raw,g,inverse){let o=JSON.parse(raw);for(const q of inverse?[...g.operations].reverse():g.operations){const op=inverse?({add:"remove",remove:"add",replace:"replace"})[q.op]:q.op,expect=inverse?q.after:q.before,value=inverse?q.before:q.after;if(q.path.length===0){if(op!=="replace"||!eq(o,expect))throw Error("Root operation");o=C(value);continue;}const p=node(o,q.path.slice(0,-1)),k=q.path.at(-1);if(op!=="add"&&!eq(p[k],expect))throw Error("Operation preimage "+JSON.stringify(q.path));if(op==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}else if(op==="add"){if(Array.isArray(p))p.splice(k,0,C(value));else{if(Object.prototype.hasOwnProperty.call(p,k))throw Error("Existing add key");p[k]=C(value);}}else p[k]=C(value);}
for(const ord of [...g.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){const keys=inverse?ord.before:ord.after,v=node(o,ord.path);if(keys.length!==Object.keys(v).length||keys.some(k=>!Object.prototype.hasOwnProperty.call(v,k)))throw Error("Object order set");const out={};for(const k of keys)out[k]=v[k];if(ord.path.length===0)o=out;else node(o,ord.path.slice(0,-1))[ord.path.at(-1)]=out;}return JSON.stringify(o,null,2)+"\n";}
for(const g of md.groups){ck("metadata before pin "+g.path,eq(g.before,P(B[g.path])));ck("metadata current pin "+g.path,eq(g.after,P(F[g.path])));ck("metadata whole forward "+g.path,apply(B[g.path],g,false)===F[g.path]);ck("metadata whole inverse "+g.path,apply(F[g.path],g,true)===B[g.path]);}
ck("metadata counts",md.group_count===9&&md.operation_count===279&&md.key_order_count===12);
const I=JSON.parse(F["INPUT_BINDINGS.json"]),oldI=JSON.parse(B["INPUT_BINDINGS.json"]),A=JSON.parse(F["CURRENT_SOURCE_AUTHORITY.json"]),G=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),M=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),T=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),Q=JSON.parse(F["QUERY_INVENTORY.json"]),scope=JSON.parse(F["PREPARATION_SCOPE.json"]),req=JSON.parse(F["CURRENT_CONTROL_REVIEW.REQUIRED.json"]);
const line=F["HOSTED_RUNNER.py"].split("\n").find(s=>s.startsWith("TARGETS = "));
const targets=JSON.parse(line.slice("TARGETS = ".length)),target=targets[0],oldTarget=oldI.ordered_targets[0];
ck("sole current target exactly equals inputs",targets.length===1&&eq(targets,I.ordered_targets));
ck("Python target literals contain no JSON-only booleans/null",!JSON.stringify(targets).replace(/"(?:\\.|[^"\\])*"/g,"").match(/\b(?:true|false|null)\b/));
ck("exact current Root source",F["source/OneEightLow111FourMiddleSuccessor.lean.txt"]===S.source&&P(S.source).git_blob_sha1==="8bc1ea9df234dd34f460f7bfb9fd663ff0742e15");
ck("unchanged whole full audit",F["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]===B["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]&&F["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]===S.audit);
ck("current source target pin",eq(target.source_pin,[P(S.source).bytes,P(S.source).sha256])&&target.source_git_sha1===P(S.source).git_blob_sha1);
for(const k of ["module","source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])ck("unchanged target "+k,eq(target[k],oldTarget[k]));
const cmd=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
ck("source commands unchanged",eq(cmd(S.source),target.source_commands));
ck("full literal commands unchanged",eq(cmd(S.audit),target.audit_commands));
ck("full source/literal inventory18/17 plus4/4",eq(Q.public_arities,[18,17])&&eq(Q.full_literal_arities,[18,17])&&Q.source_queries.length===4&&Q.audit_queries.length===4&&Q.literal_declarations===2);
ck("query inventory changes source pin only",(()=>{const q=C(Q),b=JSON.parse(B["QUERY_INVENTORY.json"]);delete q.source;delete b.source;return eq(q,b)&&eq(Q.source,P(S.source));})());
ck("graph changes only current source/proof authority",(()=>{const g=C(G),b=JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]);for(const k of ["source","proof_only_successor"]){delete g[k];delete b[k];}return eq(g,b);})());
ck("all provider rows/parts/pins exact",(()=>{const m=C(M),b=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);delete m.provenance.graph;delete b.provenance.graph;delete m.qualification;delete b.qualification;return eq(m,b);})());
ck("manifest binds current graph",eq(M.provenance.graph,P(F["SOURCE_IMPORT_CLOSURE.json"])));
ck("same52/36/72/81937768 closure counts",eq(I.count_joins,oldI.count_joins)&&eq(scope.counts,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36,parts:72,raw_bytes:81937768}));
ck("all input resources unchanged",eq(I.resources,oldI.resources)&&I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
ck("same actual executed baseline whole body",F["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]===B["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]);
ck("same current preparation accounting whole body",F["CURRENT_PREPARATION_ACCOUNTING.json"]===B["CURRENT_PREPARATION_ACCOUNTING.json"]);
ck("same opaque historical accounting in inputs",eq(I.accounting,oldI.accounting));
ck("same authority actor",eq(I.required_actual_actor,oldI.required_actual_actor)&&req.actor.agentNumber===797&&req.actor.owner==="bowen");
for(const k of ["task","grant","activation_id","current_control_review","operative_ledger"])ck("input authority unresolved "+k,I.authority[k]===null);
for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])ck("activation template unresolved "+k,T[k]===null);
ck("activation remains disabled",T.enabled===false);
ck("current review requirement unresolved",req.current_independent_control_peer===null&&req.fresh_task===null&&req.fence===null&&req.expiry===null&&req.grant===null&&req.activation===null&&req.operative_ledger===null);
ck("fresh review is Uniform, not self-approval",req.designated_independent_reviewer==="/root/uniform_gluing"&&A.current_control_peer===null);
ck("current source authority exact",eq(A.source,P(S.source))&&eq(A.full_audit,P(S.audit))&&eq(A.genuine_peer,P(S.peer))&&eq(A.peer_descriptor,P(S.descriptor)));
ck("current source peer sidecars whole-bound",eq(A.peer_member_index,P(S.index))&&eq(A.peer_readback,P(S.readback))&&eq(A.peer_carrier,P(S.carrier)));
ck("actual Root source/review publications",A.candidate_publication===S.sourcePublication&&A.review_publication===S.peerPublication&&target.source_origin_publication===S.sourcePublication&&target.source_review_publication===S.peerPublication);
ck("composite current69/9 and prior205/18",A.comparisons===69&&A.assessments===9&&A.prior_genuine_source_authority.comparisons===205&&A.prior_genuine_source_authority.assessments===18&&A.prior_genuine_source_authority.main.git_blob_sha1==="223b4ca84ff0630f10cc5031952c532fe0f76d2e");
ck("current target composite authority joins",target.source_review_blob===P(S.peer).git_blob_sha1&&target.source_peer_descriptor===P(S.descriptor).git_blob_sha1&&target.source_peer_readback===P(S.readback).git_blob_sha1&&target.source_peer_carrier===P(S.carrier).git_blob_sha1);
ck("prior CP explicitly historical",A.prior_checkpoint_role==="HISTORICAL_PRE_REFINEMENT240_ONLY");
ck("reviewer/control authorship disclosed",A.source_author==="/root"&&A.source_reviewer==="/root/cap_continuation"&&A.current_control_author==="/root/cap_continuation"&&A.independence_disclosure.includes("Uniform"));
ck("current template source authority exact",eq(T.current_source_authority_required,A)&&eq(T.required_current_source_review_pin,P(S.peer)));
ck("template executable/manifest pins",T.approved_runner_sha256===P(F["HOSTED_RUNNER.py"]).sha256&&T.approved_workflow_sha256===P(F["HOSTED_WORKFLOW.yml.txt"]).sha256&&eq(T.closed_manifest_pin,[P(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,P(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
ck("all exact query/source scopes retained",eq(I.source_scope.public_arities,[18,17])&&eq(I.source_scope.full_literal_arities,[18,17])&&I.source_scope.source_outputs===4&&I.source_scope.audit_outputs===4&&!I.source_scope.wrapper26_selected);
ck("retained109 explicitly not final approval",req.retained_observations_are_not_final_approval&&eq(req.retained_Uniform109,P(S.uniformObservations)));
ck("no source/proof rerun or native admission",A.prior_suites_repeated===0&&!A.native_admission&&A.fresh_native_authority===null);
const bodyByPath={...F,"reference/current240_refinement_peer/INDEPENDENT_SOURCE_REVIEW.json":S.peer,"reference/current240_refinement_peer/COMPLETE_DESCRIPTOR.json":S.descriptor,"reference/current240_refinement_peer/WHOLE_READBACK.json":S.readback,"reference/current240_refinement_peer/COMPLETE_MEMBER_INDEX.json":S.index,"reference/current240_refinement_peer/FULL_REVIEW_CARRIER.json":S.carrier,"reference/current240_refinement/EXACT_WRAPPER_REFINEMENT.json":S.delta,"reference/Uniform240/RETAINED_109_COMPARISONS.json":S.uniformObservations};
for(const[k,pin]of Object.entries(I.pins)){
 const old=oldI.pins[k],path=I.pin_paths[k];
 if(!eq(pin,old)||path!==oldI.pin_paths[k]){
  if(k.startsWith("prior_original240_")){const oldKey=k.slice("prior_original240_".length);ck("preserved prior input pin "+k,eq(pin,oldI.pins[oldKey])&&path===oldI.pin_paths[oldKey]);}
  else ck("changed input pin/path exact "+k,typeof bodyByPath[path]==="string"&&eq(pin,P(bodyByPath[path])));
 }
}
const templateAllowed=["approved_runner_sha256","approved_workflow_sha256","closed_manifest_pin","reused_genuine_source_peer","current_source_authority_required","required_current_source_review_pin","activation_instructions"];
const strip=(o,keys)=>{o=C(o);for(const k of keys)delete o[k];return o;};
ck("all other template state exact",eq(strip(T,templateAllowed),strip(JSON.parse(B["ACTIVATION.TEMPLATE.json"]),templateAllowed)));
const inputAllowed=["status","ordered_targets","source_scope","reused_source_peer","authority","pins","pin_paths","qualification"];
ck("all other input state exact",eq(strip(I,inputAllowed),strip(oldI,inputAllowed)));
ck("all other source scope state exact",eq(strip(I.source_scope,["source_status","source_edited","source_edit_scope"]),strip(oldI.source_scope,["source_status","source_edited","source_edit_scope"])));
ck("all other authority state exact",eq(strip(I.authority,["genuine_source_review"]),strip(oldI.authority,["genuine_source_review"])));
const cum=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]),oldCum=JSON.parse(B["EXACT_CONTROLLER_DELTA.json"]);
ck("cumulative6/8 retained",cum.runner_groups.length===6&&cum.workflow_groups.length===8);
ck("cumulative actual baseline exact",eq(cum.actual_baseline,oldCum.actual_baseline));
ck("cumulative only TARGETS group updated",cum.runner_groups.filter((g,i)=>!eq(g,oldCum.runner_groups[i])).length===1&&cum.runner_groups.some(g=>g.after==="TARGETS = "+JSON.stringify(targets)));
ck("cumulative only runner-hash group updated",cum.workflow_groups.filter((g,i)=>!eq(g,oldCum.workflow_groups[i])).length===1&&cum.workflow_groups.some(g=>g.after===P(F["HOSTED_RUNNER.py"]).sha256));
ck("cumulative binds narrow delta and frozen predecessor",eq(cum.source_authority_successor_delta,P(F["EXACT_SOURCE_AUTHORITY_BINDING_DELTA.json"]))&&eq(cum.frozen_original240_delta,P(B["EXACT_CONTROLLER_DELTA.json"])));
return{schema:"p196-sole240-wrapper-refinement-current-author-comparisons-v1",status:rows.every(r=>r.pass)?"PASS":"FAILED_CURRENT_DATA_COMPARISONS",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,prior_author332_repeated:false,prior_Uniform109_repeated:false,prior_source205_18_or69_9_repeated:false,native_or_controller_executed:false};
}
