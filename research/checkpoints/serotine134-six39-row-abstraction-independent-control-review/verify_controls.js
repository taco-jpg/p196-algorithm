function verifyRowControl(I,U,D){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ok=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
const H=t=>{const b=U.utf8encode(t),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)}};
const pin=(id,file,want)=>{const p=H(file.content);for(const k of ["bytes","sha256","git_blob"])ok(id+"."+k,p[k]===want[k],p[k]);ok(id+".actual_git",file.sha===p.git_blob);return p};
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const spans=t=>{const m=[...t.matchAll(/^(?:def|class) (\w+)/gm)];return m.map((x,i)=>({name:x[1],text:t.slice(x.index,i+1<m.length?m[i+1].index:t.length)}))};
const patch=(label,old,current,patches)=>{let f=old;for(const [i,p]of patches.entries()){ok(label+".patch."+i+".occurrences",f.split(p.before).length-1===p.count,p.label);f=f.split(p.before).join(p.after)}ok(label+".forward",f===current);let r=current;for(const [i,p]of [...patches].reverse().entries()){ok(label+".inverse."+i+".occurrences",r.split(p.after).length-1===p.count,p.label);r=r.split(p.after).join(p.before)}ok(label+".inverse",r===old)};
const identities={baseline_controller:pin("baseline.controller",I.old,I.delta.baseline.controller),current_controller:pin("current.controller",I.cur,I.contract.roles.controller),baseline_workflow:pin("baseline.workflow",I.oldWorkflow,I.delta.baseline.workflow),workflow:pin("current.workflow",I.workflow,I.contract.roles.workflow)};
pin("current.scope",I.scopeText,I.preparation.inputs.find(x=>x.path===I.prefix+"/scope.json"));
pin("baseline.peer",I.priorFile,{bytes:29643,git_blob:"de5e66064dae8b4dc5dd8a1376806ded8f869b48",sha256:"cfaaa12d8c4bdf2a8ce0722ad84fdc71239cf93a5a551a8ee302d9abbc501b44"});
ok("baseline.peer.authentic_status",I.prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&I.prior.blockers.length===0&&I.prior.checks_failed===0);
ok("baseline.peer.actual_controller",I.prior.controller.git_blob===I.old.sha);
patch("controller",I.old.content,I.cur.content,I.delta.controller_patches);
patch("workflow",I.oldWorkflow.content,I.workflow.content,I.delta.workflow_patches);
ok("controller.patch_groups",I.delta.controller_patches.length===4);
ok("controller.patch_occurrences",I.delta.controller_patches.reduce((n,p)=>n+p.count,0)===5);
ok("workflow.patch_groups",I.delta.workflow_patches.length===3);
const oldSpans=spans(I.old.content),newSpans=spans(I.cur.content);
ok("callable.names",eq(oldSpans.map(x=>x.name),newSpans.map(x=>x.name)));
ok("callable.count",oldSpans.length===27&&newSpans.length===27);
const bindings=[];for(let i=0;i<oldSpans.length;i++){const a=oldSpans[i],b=newSpans[i],p=H(b.text),declared=I.functions.bindings.find(x=>x.name===b.name);ok("callable."+a.name,a.text===b.text);ok("callable.author_pin."+a.name,declared?.bytes===p.bytes&&declared?.sha256===p.sha256);bindings.push({name:b.name,...p,unchanged:a.text===b.text})}
ok("controller.complete_function_suffix",I.old.content.slice(I.old.content.indexOf("\ndef sha("))===I.cur.content.slice(I.cur.content.indexOf("\ndef sha(")));
ok("workflow.complete_jobs",I.oldWorkflow.content.slice(I.oldWorkflow.content.indexOf("jobs:"))===I.workflow.content.slice(I.workflow.content.indexOf("jobs:")));

const C=I.scope,B=I.oldScope,t=C.targets[0];
ok("scope.schema",C.schema==="p196-width21-incoming-classification-counterexample-scope-v1");
ok("scope.six_full39",C.targets.length===6&&C.targets.reduce((n,t)=>n+t.endpoints.length,0)===39);
for(const[k,v]of Object.entries({new_module_count:6,new_endpoint_count:39,new_native_stages:18,old_module_count:15,strict_compilations:6,official_same_object_replays:6,imported_audit_processes:6,old_builds:0,old_replays:0,new_tool_builds:0,new_trace_files:0,new_ledger_entries:0,accepted_dependency_native_calls:0}))ok("scope."+k,C[k]===v&&B[k]===v);
ok("scope.original_field_set",eq(Object.keys(C),Object.keys(B)));
ok("scope.unfrozen",C.status==="UNFROZEN");
for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])ok("scope.pending."+k,C[k]===null);
ok("scope.branch",C.activation_branch==="research/serotine95-six39-row-abstraction-native-20261224");
ok("scope.schedule",eq(C.phase_schedule,C.targets.map(t=>({module:t.module,stages:["compile","replay","audit"]}))));
ok("scope.unchanged_other_five",eq(C.targets.slice(1),B.targets.slice(1)));
ok("scope.target0.before_delta",eq(B.targets[0],I.delta.target0.before));
ok("scope.target0.after_delta",eq(t,I.delta.target0.after));
ok("scope.target0.unchanged_api",["module","endpoints","imports","source_axiom_commands","audit_axiom_commands","explicit_imported_types","source_path","audit_path","audit_bytes","audit_sha256","audit_git_blob"].every(k=>eq(t[k],B.targets[0][k])));
ok("scope.descriptor.current",H(JSON.stringify(canonical(C.targets))).sha256===I.contract.target_descriptor_sha256);
ok("scope.descriptor.baseline",H(JSON.stringify(canonical(B.targets))).sha256===I.delta.baseline.target_descriptor_sha256);
ok("scope.original_custody_ready",["original_progress_ready","head74_composite_ready","additional_original_inputs_ready","cuts_custody_ready"].every(k=>C[k]===true&&B[k]===true));
ok("scope.no_other_changes",I.scopeChanges.every(x=>["/status","/source_commit","/activation_base","/activation_branch","/root_control_review","/independent_control_review"].includes(x.path)||x.path.startsWith("/targets/0/")));
ok("scope.exact_delta_count",I.scopeChanges.length===19);
function change(o,p,v){const q=p.split("/").slice(1);let a=o;for(const k of q.slice(0,-1))a=a[k];a[q.at(-1)]=v}
let sf=JSON.parse(JSON.stringify(B));for(const p of I.scopeChanges)change(sf,p.path,p.after);ok("scope.forward",eq(sf,C));
let sr=JSON.parse(JSON.stringify(C));for(const p of [...I.scopeChanges].reverse())change(sr,p.path,p.before);ok("scope.inverse",eq(sr,B));

for(const role of ["source","audit"]){pin("target0."+role,I[role],{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]});const origin=I.originDirectory.find(x=>x.path===t[role+"_origin_path"]);ok("target0."+role+".author_origin_metadata",origin?.sha===t[role+"_git_blob"]&&origin?.size===t[role+"_bytes"]&&origin?.type==="file");ok("target0."+role+".origin_commit",t[role+"_origin_commit"]==="5cf5aed39fb9c882fe3f36b303ba4468b02b8397")}
ok("target0.actual_imports",eq(I.source.content.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),t.imports));
ok("target0.audit_import",eq(I.audit.content.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),[t.module]));
for(const role of ["source","audit"])ok("target0."+role+".axiom_queries",eq([...I[role].content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
ok("target0.expanded_audit_count",[...I.audit.content.matchAll(/^example\b/gm)].length===20);
const reviewMetadata=I.reviews.find(x=>x.path===I.prefix+"/"+t.original_source_review.local_file);
ok("target0.genuine_review_copy",reviewMetadata?.sha===t.original_source_review.git_blob&&reviewMetadata?.size===t.original_source_review.bytes&&reviewMetadata?.type==="file");
ok("target0.genuine_review_origin",t.original_source_review.commit==="c2eb90d5a9d73507ae2d6cb7e42b1759be7e224a"&&t.original_source_review.path==="research/checkpoints/serotine95-incoming20-row-abstraction-independent-review/COMBINED_REVIEW.json");
const allmeta=I.directory.concat(I.continuation);for(const [role,p]of Object.entries(I.contract.roles)){if(["controller","workflow"].includes(role))continue;const m=allmeta.find(x=>x.path===p.path);ok("role."+role+".actual_git_metadata",m?.sha===p.git_blob&&m?.size===p.bytes&&m?.type==="file");const old=I.prior[role];ok("role."+role+".prior_review_identity",old?.git_blob===p.git_blob&&old?.sha256===p.sha256&&old?.bytes===p.bytes&&old?.path===p.path)}
ok("lineage.failure_partition",I.lineage.baseline.accepted_modules===0&&I.lineage.baseline.other_five_targets==="UNATTEMPTED");
ok("lineage.no_performance_claim",I.lineage.performance_claim===null&&I.lineage.proof_acceptance_claim===false);
ok("lineage.original_failure",I.lineage.baseline.commit===I.base&&I.lineage.baseline.run_id===51876429320&&I.lineage.baseline.job_id===160385342097);

function constant(text,name){const m=text.match(new RegExp("^"+name+"=([\\s\\S]*?)(?=\\n[A-Z_]+=|\\ndef )","m"));return m?m[1].trim():null}
const oPins=JSON.parse(constant(I.old.content,"INPUT_PINS")),nPins=JSON.parse(constant(I.cur.content,"INPUT_PINS"));ok("input_pin.names",eq(Object.keys(oPins),Object.keys(nPins)));for(const name of Object.keys(oPins))ok("input_pin."+name,eq(oPins[name],nPins[name]));
for(const list of ["EXPECTED_MODULES","EXPECTED_ENDPOINTS","EXPECTED_OLD_MODULES","CONTROL_PATHS","FREEZE_FIELDS"])ok("constant.unchanged."+list,constant(I.old.content,list)===constant(I.cur.content,list));
for(const [name,added]of [["EXECUTABLE_INPUT_FILES",["reviews/Incoming.RowAbstraction.COMBINED_REVIEW.json","ROW_ABSTRACTION_LINEAGE.json"]],["CONTROL_FILES",["reviews/Incoming.RowAbstraction.COMBINED_REVIEW.json","ROW_ABSTRACTION_LINEAGE.json","ROW_ABSTRACTION_CONTROL_DELTA.json","ROW_ABSTRACTION_FUNCTION_BINDINGS.json","ROW_ABSTRACTION_AUTHOR_CHECKS.json","ROW_ABSTRACTION_PREPARATION.json"]]]){const a=JSON.parse(constant(I.old.content,name)),b=JSON.parse(constant(I.cur.content,name));ok(name+".only_documentary_additions",eq(b.filter(x=>!added.includes(x)),a)&&eq(b.filter(x=>added.includes(x)),added));ok(name+".all_files_exist",added.every(x=>I.directory.concat(I.reviews).some(m=>m.path===I.prefix+"/"+x&&m.type==="file")))}
const native=newSpans.find(x=>x.name==="NativeGate").text,oldNative=oldSpans.find(x=>x.name==="NativeGate").text;
ok("native.complete_class",native===oldNative);const methods=[...native.matchAll(/^    def ([A-Za-z_]\w*)/gm)].map(m=>m[1]);ok("native.method_names",eq(methods,[...oldNative.matchAll(/^    def ([A-Za-z_]\w*)/gm)].map(m=>m[1])));
for(const s of ['CAP=8*1024**3','BUDGET=1200','FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','ALLOWED={"propext","Classical.choice","Quot.sound"}'])ok("resource."+s,I.cur.content.includes(s)&&I.old.content.includes(s));
ok("workflow.depth2",I.workflow.content.includes("fetch-depth: 2"));
ok("workflow.one_cpu",I.workflow.content.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
ok("workflow.read_only",I.workflow.content.includes("permissions:\n  contents: read\n  actions: read"));
ok("preflight.explicit_source_fetch",I.cur.content.includes('["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit]'));
ok("preflight.actual_base_ancestry",I.cur.content.includes('git("merge-base","--is-ancestor",base,"HEAD")'));
ok("preflight.review_optional_peer_preserved",I.cur.content.includes('if scope["independent_control_review"] is not None:'));
ok("report.contract.role_count",Object.keys(I.contract.roles).length===7);
ok("report.contract.counts",eq(I.contract.counts,{new_module_count:6,new_endpoint_count:39,new_native_stages:18,old_module_count:15}));
ok("report.contract.pending_fields",I.contract.root_control_review===null&&I.contract.independent_control_review===null);
ok("commit.final_tree",I.commit.tree.sha==="9f119b792d3ee3feb928577e56c19ce2fe0753d2");
ok("commit.final_parent",eq(I.commit.parents.map(x=>x.sha),["6784e498c214a4d5d72429ae43fc4d0e5a99e6f4"]));
ok("commit.prepared_parent",eq(I.preparedCommit.parents.map(x=>x.sha),[I.base]));
const modified=["CONTROL_REVIEW_CONTRACT.json","prepare_head312_fourth_gate.py","research-serotine95-head312-fourth.yml.txt","scope.json","sources/OuterSevenFourNineNineNineSixthProfile.lean.txt"],added=["ROW_ABSTRACTION_AUTHOR_CHECKS.json","ROW_ABSTRACTION_CONTROL_DELTA.json","ROW_ABSTRACTION_FUNCTION_BINDINGS.json","ROW_ABSTRACTION_LINEAGE.json","ROW_ABSTRACTION_PREPARATION.json","ROW_ABSTRACTION_READBACK_RECEIPT.json","reviews/Incoming.RowAbstraction.COMBINED_REVIEW.json"];
ok("commit.exact_modified",eq(I.comparison.files.filter(x=>x.status==="modified").map(x=>x.filename).sort(),modified.map(x=>I.prefix+"/"+x).sort()));
ok("commit.exact_added",eq(I.comparison.files.filter(x=>x.status==="added").map(x=>x.filename).sort(),added.map(x=>I.prefix+"/"+x).sort()));
ok("commit.no_other_paths",I.comparison.files.length===12&&!I.comparison.too_large&&I.comparison.ahead_by===2);
return{schema:"p196-six39-row-repair-independent-static-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,identities,function_bindings:bindings,native_methods:methods,blockers:checks.filter(x=>!x.pass),original_log_requests:0,original_artifact_body_requests:0,native_calls:0,python_execution:false,source_mathematics_reverification:false};
}
