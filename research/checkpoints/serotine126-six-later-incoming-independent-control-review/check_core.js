function reviewSixCore(I,H,pythonRegions,checkSourceContracts){
const checks=[],C=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
const F=I.files,B=I.baseline,G=I.identity.gate,S=JSON.parse(F["scope.json"]),D=JSON.parse(F["CONTROL_DELTA.json"]),FB=JSON.parse(F["FUNCTION_BINDINGS.json"]),K=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]),M=JSON.parse(F["PREPARATION_MANIFEST.json"]),L=JSON.parse(F["NATIVE_ATTEMPT_LINEAGE.json"]),P=JSON.parse(F["PROJECT_CLOSURE.json"]),E=I.expected_selection;
function statement(text,name){const start=text.indexOf("\n"+name+"=")+1;if(start===0&&!text.startsWith(name+"="))throw Error("No assignment "+name);let end=start+name.length+1,n=0,q=false,esc=false;for(;end<text.length;end++){const c=text[end];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')q=false;continue;}if(c==='"'){q=true;continue;}if(c==="["||c==="{")n++;if(c==="]"||c==="}")n--;if(c==="\n"&&n===0)break;}return{raw:text.slice(start,end),value:JSON.parse(text.slice(start+name.length+1,end))};}
let expect=B["prepare_affine_nine_consumers_gate.py"];const patches=[];
function replace(before,after,id){if(expect.split(before).length!==2)throw Error("Nonunique independent replacement "+id);patches.push({before,after});expect=expect.replace(before,after);}
replace('"""Inactive three new modules/full-three successor with six original import-only modules."""','"""Inactive six new modules/full-seven successor with six original import-only modules."""',"display");
for(const[name,value]of Object.entries({EXPECTED_MODULES:E.targets.map(x=>x.module),EXPECTED_ENDPOINTS:E.targets.flatMap(x=>x.endpoints),TARGET_DESCRIPTOR_SHA:E.target_descriptor_sha256})){const q=statement(expect,name);replace(q.raw,name+"="+(typeof value==="string"?JSON.stringify(value):JSON.stringify(value,null,1)),name);}
const pins=statement(expect,"INPUT_PINS");for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const q=H(F[name]);pins.value[name]={bytes:q.bytes,sha256:q.sha256};}replace(pins.raw,"INPUT_PINS="+JSON.stringify(pins.value,null,1),"input pins");
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const x=statement(expect,name),idx=x.value.findIndex(s=>s.startsWith("reviews/")),count=x.value.filter(s=>s.startsWith("reviews/")).length;x.value.splice(idx,count,...E.targets.map(t=>t.original_source_review.local_file));replace(x.raw,name+"="+JSON.stringify(x.value,null,1),name);}
const literals=[
['assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-three-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-six-scope-v1"'],
['assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==3','assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==7'],
['assert scope["old_module_count"]==6 and scope["new_native_stages"]==9','assert scope["old_module_count"]==6 and scope["new_native_stages"]==18'],
['assert review["new_module_count"]==3 and review["new_endpoint_count"]==3','assert review["new_module_count"]==6 and review["new_endpoint_count"]==7'],
['assert review["old_module_count"]==6 and review["new_native_stages"]==9','assert review["old_module_count"]==6 and review["new_native_stages"]==18'],
['assert project["old_module_count"]==6 and project["new_module_count"]==3','assert project["old_module_count"]==6 and project["new_module_count"]==6'],
['assert project["new_endpoint_count"]==3 and project["new_native_stages"]==9','assert project["new_endpoint_count"]==7 and project["new_native_stages"]==18'],
['assert index in (0,1,2)','assert index in (0,1,2,3,4,5)'],
['assert len(self.receipts)==9 and len(self.accepted)==3','assert len(self.receipts)==18 and len(self.accepted)==6'],
['"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3,','"modules":self.accepted,"endpoint_count":7,"explicit_imported_types":7,'],
['"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,','"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,'],
['for index in range(1,4):','for index in range(1,7):']];
for(const[a,b]of literals)replace(a,b,a);
C("whole controller independent exact reconstruction",expect===F["prepare_affine_nine_consumers_gate.py"]);
C("all nineteen author frames equal independently derived frames",eq(D.controller.patches.map(x=>({before:x.before,after:x.after})),patches)&&patches.length===19);
let inverse=expect;for(const q of [...patches].reverse()){if(inverse.split(q.after).length!==2)throw Error("Ambiguous inverse");inverse=inverse.replace(q.after,q.before);}C("whole controller inverse",inverse===B["prepare_affine_nine_consumers_gate.py"]);
C("complete controller text frames and exact pins",D.controller.complete_before===inverse&&D.controller.complete_after===expect&&pin(inverse,D.controller.before)&&pin(expect,D.controller.after));
const wpatches=[
['name: Verify Serotine95 three new affine consumers with three complete endpoints','name: Verify Serotine95 six new affine consumers with seven complete endpoints'],
['      - name: Check three reviewed modules, three endpoints and six original imports','      - name: Check six reviewed modules, seven endpoints and six original imports'],
['      - name: Three strict compiles, official same-object replays and three-type imported audits','      - name: Six strict compiles, official same-object replays and seven-type imported audits']].map(([before,after])=>({before,after}));
let workflow=B["research-serotine95-affine-nine-consumers.yml.txt"];for(const q of wpatches){if(workflow.split(q.before).length!==2)throw Error("Workflow substitution");workflow=workflow.replace(q.before,q.after);}
C("whole workflow independent three-label reconstruction",workflow===F["research-serotine95-affine-nine-consumers.yml.txt"]&&eq(D.workflow.patches.map(x=>({before:x.before,after:x.after})),wpatches));
let wi=workflow;for(const q of [...wpatches].reverse())wi=wi.replace(q.after,q.before);
C("workflow inverse and complete frames",wi===B["research-serotine95-affine-nine-consumers.yml.txt"]&&D.workflow.complete_before===wi&&D.workflow.complete_after===workflow);
C("workflow exact before and after pins",pin(wi,D.workflow.before)&&pin(workflow,D.workflow.after));
C("strict flags resource limits and parser pins unchanged",["FLAGS","CAP","BUDGET","CLOSURE_SHA","PROVIDER_SHA","VERIFIER_SHA","FREEZE_FIELDS"].every(name=>{const r=new RegExp("^"+name+"=.*$","m");return expect.match(r)?.[0]===inverse.match(r)?.[0];}));
const before=pythonRegions(inverse),after=pythonRegions(expect),recorded=FB.controller.regions;
C("all thirty-five Python regions",before.length===35&&after.length===35&&recorded.length===35);
for(let i=0;i<after.length;i++){const a=after[i],b=before[i],r=recorded[i];C("full function frame "+a.name,a.name===b.name&&a.name===r.name&&a.kind===b.kind&&a.kind===r.kind&&pin(b.body,r.before)&&pin(a.body,r.after)&&r.unchanged===(a.body===b.body));}
C("only five count-check callables and enclosing class change",eq(after.filter((a,i)=>a.body!==before[i].body).map(x=>x.name),["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"]));
const whole=after.filter(x=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage.")),unchanged=whole.filter(x=>x.body===before.find(y=>y.name===x.name).body);
C("32 whole callables with 27 exact bodies",whole.length===32&&unchanged.length===27&&FB.controller.whole_callables===32&&FB.controller.unchanged_whole_callables===27);
C("both nested closures unchanged",after.filter(x=>x.name.startsWith("NativeGate.stage.")).every(x=>x.body===before.find(y=>y.name===x.name).body)&&FB.controller.nested_closures===2&&FB.controller.unchanged_nested_closures===2);

C("fixed scope and independently bound six targets",S.schema==="p196-r95-affine-nine-consumers-fixed-six-scope-v1"&&eq(S.targets,E.targets)&&S.new_module_count===6&&S.new_endpoint_count===7&&S.new_native_stages===18&&S.old_module_count===6);
C("core remains unfrozen and unapproved",S.status==="UNFROZEN"&&S.source_commit===null&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
C("scope preserves no-old-build and no-canonical-credit guards",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false&&S.target_sources_unchanged===true&&S.authentic_original_receipt_binding===true&&S.pending119_dependencies.length===0);
C("full inventory equals independent literal extraction",F["FULL_TYPE_INVENTORY.json"]===E.inventory_text);
C("whole project closure equals independent reconstruction",F["PROJECT_CLOSURE.json"]===E.project_text);
C("all current imports only existing Foundation",S.targets.every(x=>eq(x.imports,["P196.Foundations.LychrelDigitSums"])));
C("old six closure and topological order exact",eq(P.old_modules,I.baseline_project.old_modules)&&eq(P.project_order.slice(0,6),I.baseline_project.project_order.slice(0,6))&&P.unselected_dependencies.length===0&&P.native_reexecution_of_old===0);
for(const name of ["original_provider.py","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","restore_original_members.py","minimal-dependency-closure.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json"])C("unchanged original restoration input "+name,F[name]===B[name]);
const graft=JSON.parse(F["ORIGINAL_GIT_BINDINGS.json"]),add=JSON.parse(F["ADDITIONAL_ORIGINAL_IMPORTS.json"]);
C("111 original grafts and five additional import records",graft.grafts.length===111&&add.modules.length===5&&add.new_original_acquisitions===0&&add.new_intake_invocations===0&&add.new_proof_commands===0);
C("actual original-member subtree unchanged",I.core_gate.tree.find(x=>x.path==="original-members").sha===I.baseline_gate.tree.find(x=>x.path==="original-members").sha&&I.core_gate.tree.find(x=>x.path==="original-members").sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
C("standard eight-role contract",K.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&K.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&eq(Object.keys(K.roles).sort(),Object.keys(roles).sort()));
for(const[role,path]of Object.entries(roles)){const q=K.roles[role],e=I.core_gate.tree.find(x=>x.path===path);C("exact current role "+role,q.path===G+"/"+path&&pin(F[path],q)&&e.sha===q.git_blob&&e.size===q.bytes);}
C("core contract remains unbound",K.reviewed_commit===null&&K.source_snapshot===null&&K.new_module_count===6&&K.new_endpoint_count===7&&K.new_native_stages===18&&K.old_module_count===6&&K.target_descriptor_sha256===E.target_descriptor_sha256);
const sources=[],api=JSON.parse(F["SOURCE_API_BINDINGS.json"]);
for(let i=0;i<S.targets.length;i++){
 const t=S.targets[i],row=I.origins[i],sp=t.source_path.slice(G.length+1),ap=t.audit_path.slice(G.length+1),rp=t.original_source_review.local_file,report=JSON.parse(F[rp]);
 C(t.module+" original source and audit byte preservation",F[sp]===row.source&&F[ap]===row.audit);
 C(t.module+" exact complete genuine report",pin(F[rp],t.original_source_review)&&eq(report,row.report));
 const be=api.targets[i];
 C(t.module+" complete API documentary maps",be.module===t.module&&eq(be.endpoints,t.endpoints)&&eq(be.full_public_types,report.full_public_types)&&eq(be.full_expanded_types,report.full_expanded_types));
 sources.push({role:row.role,source:F[sp],audit:F[ap],report,report_pin:row.report_pin});
}
const sourceResult=checkSourceContracts(sources,H);
for(const c of sourceResult.checks)checks.push({id:"current source contract: "+c.id,status:c.status});
C("exact forty-two accepted exclusions in both manifest and lineage",eq(M.known_accepted_targets_excluded,I.expected_exclusions)&&eq(L.known_accepted_targets_excluded,I.expected_exclusions)&&M.known_accepted_targets_excluded.length===42);
C("current membership disjoint from all accepted exclusions",S.targets.every(t=>!I.expected_exclusions.includes(t.module)));
C("actual saved acceptance and executed scope copies exact",F["six-later-incoming-baseline/ORIGINAL_RESULT.json"]===I.saved_result_text&&F["six-later-incoming-baseline/EXECUTED_SCOPE.json"]===I.executed_scope_text);
C("actual successful partition and accepted records retained",eq(L.prior.accepted_records,I.saved_result.accepted)&&eq(L.prior.partition,I.saved_result.partition)&&L.prior.checks_passed===327&&L.prior.checks_failed===0&&L.prior.accepted_module_count===3&&L.prior.accepted_endpoint_count===3&&L.prior.native_stage_count===9);
C("no reparse or accepted proof execution",L.original_transcript_reparsed===false&&L.original_requests===0&&L.accepted_proof_reexecutions===0&&L.native_actions===0);
C("both actual current-custody baseline control bodies copied exactly",F["six-later-incoming-baseline/COMBINED_CONTROL_REVIEW.json"]===I.baseline_peer_text&&F["six-later-incoming-baseline/ROOT_CONTROL_REVIEW.json"]===I.baseline_root_text);
const BB=JSON.parse(F["BASELINE_BINDINGS.json"]);
C("321b provenance and b672 current custody remain distinct",BB.genuine_control.commit==="b672c39992a5221805d8c3eaeeea92c4b29836a9"&&BB.original_report_provenance==="321b6d6d00ee69fe31b67e7dc2b5610875aafafb"&&BB.current_genuine_joint_final==="b487a28fa6e328f21a926e45a6cd3c9d966fa549");
function diff(x,y,path=[]){if(eq(x,y))return [];if(x&&y&&typeof x==="object"&&typeof y==="object"&&!Array.isArray(x)&&!Array.isArray(y))return [...new Set([...Object.keys(x),...Object.keys(y)])].flatMap(k=>diff(x[k],y[k],path.concat(k)));return[{path,before:x,after:y}];}
const frames=JSON.parse(F["METADATA_DELTA.json"]).frames;
C("five complete metadata frames",frames.length===5);
for(const x of frames)C("metadata complete frame and semantic inverse "+x.path,x.complete_before===B[x.path]&&x.complete_after===F[x.path]&&pin(x.complete_before,x.before)&&pin(x.complete_after,x.after)&&eq(diff(JSON.parse(x.complete_before),JSON.parse(x.complete_after)),x.semantic_changes));

C("actual core tree and ordered parent vector",I.core_metadata.sha===I.identity.core&&I.core_metadata.tree.sha===I.identity.core_tree&&eq(I.core_metadata.parents.map(x=>x.sha),I.identity.expected_parents)&&eq(M.additional_ancestry,I.identity.expected_parents.slice(1))&&M.publication_parent===I.identity.expected_parents[0]);
const reach=JSON.parse(F["REACHABILITY_REQUIREMENTS.json"]);
for(const x of reach.selected_source_and_report_paths){const path=x.path_from_intended_parent;C("actual ancestry "+x.role+" "+(x.module||x.sha),I.identity.expected_parents.includes(path[0])&&path[path.length-1]===x.sha&&path.every((sha,i)=>I.ancestry[sha]&&(i===path.length-1||I.ancestry[sha].parents.some(p=>p.sha===path[i+1]))));}
C("both future current control reviews required as activation ancestors",reach.current_control_review_commits_pending===true&&M.actual_control_ancestry_required_before_activation===true&&M.current_controls.root===null&&M.current_controls.independent===null);
C("preparer authorship and prior source-peer participation disclosed",M.source_authorship.control_preparer==="Incoming /root/incoming_repair_gate"&&M.source_authorship.source_roles.length===6&&M.source_authorship.source_preparation_edits===0);
C("preparation source native original binary intake and ref actions zero",Object.values(M.operations).every(x=>x===0)&&M.activation_allowed===false&&M.expected_native_head===null);
C("actual returned-text author reproduction exact and distinct",I.author_reproduction.status==="EXACT_SERIALIZED_INPUT_REPRODUCTION_PASS"&&I.author_reproduction.actual_static_checks_passed===280&&I.author_reproduction.actual_static_checks_failed===0&&I.author_reproduction.generated_file_count===70&&I.author_reproduction.all_generated_texts_and_pins_match===true);
return{schema:"p196-r126-six-later-incoming-core-review-v1",status:checks.every(x=>x.status==="PASS")?"CORE_CONTROL_SOURCE_PASS_FINAL_BINDING_PENDING":"CURRENT_CORE_REVIEW_FAILED",reviewed_commit:I.identity.core,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,failed_checks:checks.filter(x=>x.status==="FAIL"),independent_controller_patches:patches,independent_workflow_patches:wpatches,source_contract_result:sourceResult,current_control_approval:false,native_acceptance:false};
}