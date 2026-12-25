function validateDepthRepair(F,T,PT,H) {
 const checks=[], summaries={}, root="/workspace/scratch/41adaf5a294f/", module="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth";
 const check=(ok,label)=>{if(!ok)throw Error(label);checks.push(label);};
 const J=p=>JSON.parse(F[p].raw), raw=p=>F[p].raw, hash=s=>H(s).sha256;
 const canon=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))]))):x);
 const eq=(a,b)=>canon(a)===canon(b), dump=x=>JSON.stringify(x,null,2)+"\n";
 const rows={}; for(const side of ["compile","hosted"]) {
  check(T[side].truncated===false,"complete current "+side+" tree");
  check(PT[side].truncated===false,"complete accepted parent "+side+" tree");
  rows[side]=new Map(T[side].tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  check(rows[side].size===(side==="compile"?107:120),side+" file count");
  const hp=side==="compile"?"history/original_first_compile_preparation/":"history/original_hosted_first_compile/";
  const parents=PT[side].tree.filter(r=>r.type==="blob");
  check(parents.length===(side==="compile"?77:82),side+" parent count");
  for(const p of parents){const q=rows[side].get(hp+p.path);check(q&&q.sha===p.sha&&q.size===p.size&&q.mode===p.mode,"retained "+side+"/"+p.path);}
 }
 for(const [p,r] of Object.entries(F)){const slash=p.indexOf("/"),side=p.slice(0,slash),name=p.slice(slash+1),t=rows[side].get(name);check(t&&t.sha===r.git_blob&&t.size===r.bytes&&t.mode==="100644","raw tree "+p);check(H(r.raw).bytes===r.bytes&&hash(r.raw)===r.sha256,"raw SHA "+p);}
 for(const side of ["compile","hosted"]){
  const mp=side==="compile"?"preparation_manifest.json":"source_manifest.json", hp=side==="compile"?"history/original_first_compile_preparation/":"history/original_hosted_first_compile/";
  const m=J(side+"/"+mp),pm=J(side+"/"+hp+mp),pmap=new Map(pm.files.map(r=>[r.path,r]));
  check(m.files.length+1===rows[side].size&&m.files_excluding_manifest===m.files.length,side+" exact manifest count");
  check(new Set(m.files.map(r=>r.path)).size===m.files.length,side+" unique manifest paths");
  let total=0;for(const r of m.files){const t=rows[side].get(r.path);check(t&&t.size===r.bytes&&/^[0-9a-f]{64}$/.test(r.sha256),side+" manifest path "+r.path);total+=r.bytes;
   const rr=F[side+"/"+r.path];if(rr)check(rr.sha256===r.sha256,side+" manifest raw hash "+r.path);else{
    check(r.path.startsWith(hp),side+" unloaded bytes inherited only "+r.path);const pr=pmap.get(r.path.slice(hp.length));check(pr&&pr.sha256===r.sha256&&pr.bytes===r.bytes,side+" inherited manifest "+r.path);
   }
  }check(total===m.bytes_excluding_manifest,side+" manifest byte sum");
 }
 function positions(s,sub){const a=[];let p=0;while((p=s.indexOf(sub,p))!==-1){a.push(p);p+=sub.length;}return a;}
 function patch(s,old,next,ps){for(const p of [...ps].reverse()){check(s.slice(p,p+old.length)===old,"exact replacement occurrence");s=s.slice(0,p)+next+s.slice(p+old.length);}return s;}
 function derivative(name,parent,current,d){
  const es=d.edits;check(hash(parent)===d.parent_sha256&&hash(current)===d.sha256,name+" parent/result pins");let s=parent;
  for(let i=0;i<es.length;i++){const e=es[i];check(hash(s)===e.before_sha256&&H(s).bytes===e.before_bytes,name+" before "+i);check(eq(positions(s,e.old),e.positions)&&e.positions.length===e.count,name+" positions "+i);s=patch(s,e.old,e.new,e.positions);check(hash(s)===e.after_sha256&&H(s).bytes===e.after_bytes,name+" after "+i);check(eq(e.positions.map((p,j)=>p+j*(e.new.length-e.old.length)),e.result_positions) && e.result_positions.every(p=>s.slice(p,p+e.new.length)===e.new),name+" exact inserted result positions "+i);}
  check(s===current,name+" full forward bytes");for(let i=es.length-1;i>=0;i--){const e=es[i];s=patch(s,e.new,e.old,e.result_positions);check(hash(s)===e.before_sha256,name+" inverse step "+i);}check(s===parent,name+" full inverse bytes");summaries[name]={edits:es.length,parent_sha256:hash(parent),sha256:hash(current),forward_exact:true,inverse_exact:true};
 }
 const cd=J("compile/derivation.json");
 derivative("harness",raw("compile/history/original_first_compile_preparation/harness/compile_new_module.py"),raw("compile/harness/compile_new_module.py"),cd.harness);
 for(const [name,par,p,d] of [
 ["controller","hosted/history/original_hosted_first_compile/run_first_compile.py","hosted/run_first_compile.py","hosted/derivations/controller.json"],
 ["installer","hosted/history/original_hosted_first_compile/install_new_source.py","hosted/install_new_source.py","hosted/derivations/installer.json"],
 ["restorer","hosted/history/original_hosted_first_compile/restore_inputs.py","hosted/restore_inputs.py","hosted/derivations/restorer.json"],
 ["diagnostic","hosted/history/rank_diagnostics/print_retained_diagnostics.py","hosted/print_retained_diagnostics.py","hosted/derivations/diagnostic_printer.json"],
 ["workflow","hosted/history/rank_diagnostics/workflow.yml.draft","hosted/workflow.yml.draft","hosted/derivations/workflow.json"]])derivative(name,raw(par),raw(p),J(d));
 for(const [p,d]of Object.entries(cd.metadata)){const oldraw=raw("compile/history/original_first_compile_preparation/"+p),newraw=raw("compile/"+p);check(hash(oldraw)===d.parent_sha256&&hash(newraw)===d.sha256,"metadata pins "+p);const a=JSON.parse(oldraw),b=JSON.parse(newraw),x=JSON.parse(oldraw);
  for(const e of d.changes){check(Object.hasOwn(x,e.key)===e.old_present&&(!e.old_present||eq(x[e.key],e.old)),"metadata old "+p+"/"+e.key);if(e.new_present)x[e.key]=e.new;else delete x[e.key];}
  check(eq(x,b)&&dump(x)===newraw,"metadata exact forward "+p);for(const e of [...d.changes].reverse()){if(e.old_present)x[e.key]=e.old;else delete x[e.key];}check(eq(x,a)&&dump(x)===oldraw,"metadata exact inverse "+p);
 }
 const repair=J("compile/history/repair_source/repair.json");let lean=raw("compile/history/original_failure/source.lean.txt");
 check(hash(lean)===repair.original_source_sha256,"original failed source");
 for(const e of repair.changes){check(hash(lean)===e.before_sha256&&positions(lean,e.before).length===e.occurrences,"private repair input");lean=lean.split(e.before).join(e.after);check(hash(lean)===e.after_sha256,"private repair output");}
 check(lean===raw("compile/ProfileReachDepth.lean.txt")&&repair.changes.length===2,"two exact private proof repairs");
 for(const e of [...repair.changes].reverse())lean=lean.split(e.after).join(e.before);
 check(lean===raw("compile/history/original_failure/source.lean.txt"),"whole Lean inverse");
 const sourceReview=J("compile/independent_source_review.json"),plan=J("compile/first_compile_plan.json"),host=J("hosted/plan.json"),ep=J("compile/harness/endpoint_plan.json"),inv=J("compile/harness/import_inventory.json"),inputs=J("compile/harness/execution_inputs.json"),oldInputs=J("compile/history/original_first_compile_preparation/harness/execution_inputs.json"),oldInv=J("compile/history/original_first_compile_preparation/harness/import_inventory.json");
 check(sourceReview.status==="PASS_PROFILE_REACH_DEPTH_COMPILER_ERROR_REPAIR_SOURCE"&&sourceReview.source_sha256===plan.source_sha256&&sourceReview.public_statements_and_bodies_unchanged===8,"accepted separate semantic repair review");
 check(sourceReview.exact_private_proof_edits===2&&sourceReview.compiler_calls===0&&sourceReview.full_kernel_acceptance===false,"source review is uncompiled only");
 check(eq(inputs.protected_files,oldInputs.protected_files)&&inputs.protected_files.length===819,"all 819 original expectations unchanged");
 check(eq(inv.modules,oldInv.modules)&&eq(inv.direct_imports,oldInv.direct_imports)&&inv.modules.length===79,"all 79 accepted import rows unchanged");
 const im=new Map(inv.modules.map(r=>[r.module,r]));check(im.size===79&&!im.has(module),"unique accepted imports without new target");
 const seen=new Set(),active=new Set();function visit(m){check(im.has(m),"existing dependency "+m);if(seen.has(m))return;check(!active.has(m),"acyclic dependency "+m);active.add(m);for(const n of im.get(m).direct_p196_imports)visit(n);active.delete(m);seen.add(m);}for(const m of inv.direct_imports)visit(m);check(seen.size===79,"exact transitive 79-import closure");
 const imports=raw("compile/ProfileReachDepth.lean.txt").split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/)).filter(x=>x.startsWith("P196."));
 check(eq(imports,inv.direct_imports),"actual source direct import");
 const expected=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r.sha256]));check(Object.keys(expected).length===819,"unique protected paths");
 for(const r of inputs.protected_files)check(r.path.startsWith(root)&&/^[0-9a-f]{64}$/.test(r.sha256),"protected path/hash "+r.path);
 for(const r of inv.modules){check(expected[root+r.source]===r.source_sha256,"accepted source protected "+r.module);check(expected[root+r.object]===r.object_sha256&&r.object_bytes>=64,"accepted object protected "+r.module);}
 const req=J("hosted/requirements.json");check(raw("hosted/requirements.json")===raw("hosted/history/original_hosted_first_compile/requirements.json"),"entire original requirements byte-identical");
 check(req.destinations.length===819&&Object.keys(req.contents).length===542&&req.required_paths===819&&req.distinct_payloads===542,"exact restoration 819/542 scope");
 check(eq(Object.fromEntries(req.destinations.map(r=>[r.path,r.sha256])),expected),"restoration equals all old expectations");
 for(const r of req.destinations){const c=req.contents[r.content_key];check(c&&c.sha256===r.sha256&&c.bytes===r.bytes&&r.content_key===r.sha256,"exact content locator "+r.path);}
 const target=root+"anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileReachDepth.lean";
 check(!(target in expected)&&!((target.slice(0,-5)+".olean")in expected)&&req.new_target_object_in_inputs===false,"no old/new target restored");
 const failure=J("compile/history/original_failure/receipt.json"),bound=J("compile/original_failure_boundary.json");
 check(failure.status==="COMPILER_ERROR"&&Number.isInteger(failure.returncode)&&failure.returncode===1&&failure.module===module,"actual original compiler error");
 check(!Object.hasOwn(failure,"object_sha256")&&!Object.hasOwn(failure,"object_bytes"),"original failed target has no object");
 check(failure.protected_inputs_unchanged===true&&eq(failure.protected_inputs_before,failure.protected_inputs_after)&&eq(failure.protected_inputs_before,{...expected,[target]:repair.original_source_sha256}),"original 820 expectations retained exactly");
 check(hash(raw("compile/history/original_failure/receipt.json"))===bound.original_receipt_sha256&&hash(raw("compile/history/original_failure/compiler.log"))===bound.original_log_sha256,"original raw failure/log binding");
 check(bound.original_run_id===51773701420&&bound.original_job_id===160056905254&&bound.original_source_commit==="998984c58a96bb4054c690c2764a2142ae81b279"&&bound.original_run_attempt===1,"original provider provenance");
 check(eq(failure.command,bound.original_command)&&failure.stage_path===bound.original_stage&&failure.workspace_attempt===bound.original_workspace_attempt,"original compile command and stage");
 check(failure.timeout_seconds===60&&failure.virtual_memory_limit_bytes===8589934592&&failure.official_replay===false&&failure.old_import_build===false,"original resource/proof boundaries");
 function norm(p){const parts=(p.startsWith("/")?p:root+p).split("/"),out=[];for(const x of parts){if(!x||x===".")continue;if(x==="..")out.pop();else out.push(x);}return "/"+out.join("/");}
 const rcCompile=J("compile/accepted_dependency_evidence/rc_compile_receipt.json"),rcInvocation=J("compile/accepted_dependency_evidence/rc_invocation.json"),rcPrimary=J("compile/accepted_dependency_evidence/rc_primary.json");
 check(rcCompile.status==="COMPILER_SUCCESS"&&rcCompile.protected_inputs_unchanged&&Object.keys(rcCompile.protected_inputs_before).length===237,"genuine accepted Rc compile evidence");
 check(rcInvocation.status==="PASS"&&Object.keys(rcInvocation.protected_before).length===968&&eq(rcInvocation.protected_before,rcInvocation.protected_after),"genuine accepted Rc full 968 map");
 check(rcPrimary.status==="PASS"&&rcPrimary.incomplete_modules===0&&rcPrimary.fresh_endpoint_audits===8&&eq(rcPrimary.protected_inputs,rcInvocation.protected_before),"accepted Rc primary");
 for(const [p,h]of Object.entries(rcCompile.protected_inputs_before))check(expected[norm(p)]===h,"preserved Rc compile expectation "+p);
 for(const [p,h]of Object.entries(rcInvocation.protected_before))check(expected[norm(p)]===h,"preserved Rc official expectation "+p);
 const links={"source_sha256":"compile/ProfileReachDepth.lean.txt","harness_sha256":"compile/harness/compile_new_module.py","execution_inputs_sha256":"compile/harness/execution_inputs.json","inventory_sha256":"compile/harness/import_inventory.json","endpoint_plan_sha256":"compile/harness/endpoint_plan.json"};
 for(const [key,p]of Object.entries(links))check(plan[key]===F[p].sha256&&host[key]===F[p].sha256,"current source pin "+key);
 for(const [key,p]of Object.entries({"workflow_sha256":"hosted/workflow.yml.draft","restorer_sha256":"hosted/restore_inputs.py","installer_sha256":"hosted/install_new_source.py","requirements_sha256":"hosted/requirements.json","parent_source_inventory_sha256":"hosted/history/parent_source_inventory.json","original_failure_boundary_sha256":"hosted/history/original_failure_boundary.json","scope_authorization_sha256":"hosted/history/hosted_scope_authorization.json","actual_count_derivation_sha256":"hosted/history/actual_count_derivation.json","runtime_restorer_sha256":"hosted/helpers/restore_runtime_portable.py","artifact_downloader_sha256":"hosted/helpers/download_bootstrap_artifacts.py"}))check(host[key]===F[p].sha256,"hosted source pin "+key);
 check(host.source_api_review_sha256===F["compile/independent_source_review.json"].sha256&&plan.source_review_sha256===host.source_api_review_sha256,"source review binding");
 check(host.first_timeout_seconds===60&&host.per_attempt_maximum_seconds===1200&&host.address_space_limit_bytes===8589934592&&host.lean_threads===1&&host.stack_kib===262144,"original strict resource limits");
 check(eq(host.compiler_command,plan.proposed_argv)&&host.hosted_target_compile_limit===1&&host.official_replays===0&&host.old_proof_replays===0&&host.old_import_compiles===0,"one repaired compile only");
 check(host.global_target_compile_ordinal===2&&host.repaired_source_local_attempt===1&&host.original_workflow_rerun_allowed===false&&host.full_kernel_acceptance===false,"distinct repaired-source semantics");
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","compile_operations_review_sha256","independent_hosted_review_sha256"])check(host[k]===null,"future binding remains null "+k);
 check(eq(host.endpoints,ep.endpoints.map(x=>ep.namespace+"."+x))&&ep.endpoints.length===8,"eight exact fully qualified endpoint names");
 const pi=J("hosted/history/parent_source_inventory.json");check(pi.files.length===107,"all phase files exposed to coordinator");for(const r of pi.files){const t=rows.compile.get(r.path);check(t&&t.sha===r.git_blob&&t.size===r.bytes,"phase exact hosted inventory "+r.path);const f=F["compile/"+r.path];if(f)check(f.sha256===r.sha256,"phase inventory raw hash "+r.path);}
 const controller=raw("hosted/run_first_compile.py"),installer=raw("hosted/install_new_source.py"),harness=raw("compile/harness/compile_new_module.py"),printer=raw("hosted/print_retained_diagnostics.py"),workflow=raw("hosted/workflow.yml.draft");
 check(controller.includes("PLAN_SHA = '"+F["hosted/plan.json"].sha256+"'"),"literal hosted plan bound");
 check(controller.indexOf("previous_failure = original_failure_boundary")<controller.indexOf("state['phase'] = 'EXACT_INPUT_RESTORATION'"),"original failure checked before restoration");
 check(controller.includes("need(original_failure_boundary(package, plan, inputs) == previous_failure,"),"original failure checked after compile");
 check(controller.includes("state['compile_helper_invocations'] = 1\n    child(plan['compiler_command']")&&controller.match(/child\(plan\['compiler_command'\]/g).length===1,"sole compiler helper dispatch");
 check(controller.includes("checked(stage / 'compiler.log', cr['compiler_log_sha256'])")&&controller.includes("normalized == expected_normal")&&controller.includes("Original full 819 map and new source preserved"),"genuine output and full protection readback");
 check(installer.includes("REVIEW_SHA = None")&&installer.includes("PASS_PROFILE_REACH_DEPTH_REPAIR_FIRST_COMPILE_SOURCE")&&installer.includes("0a3078842a446cbc25d657dfae9c5b4d9c08c1c2"),"installer fails closed before final review binding");
 check(harness.includes("lean-4.19.0-linux") && harness.includes("-DwarningAsError=true") && harness.includes("-j1") && harness.includes("1<=args.seconds<=1200") && harness.includes("1<=args.stack_kib<=262144") && harness.includes("resource.RLIMIT_AS"),"retained strict compiler and resource guards");
 const selectors=[...printer.matchAll(/^\s+\('([a-z_]+)', (.+), (ROOT|STAGING|workspace)\),$/gm)].map(m=>({role:m[1],expression:m[2],root:m[3]}));check(selectors.length===23&&new Set(selectors.map(r=>r.role)).size===23,"23 exact unique diagnostic selections");
 check(eq(selectors.slice(-3).map(r=>r.role),["compiler_stage_object","compiler_stage_source_snapshot","compiled_only_report"]),"three additional actual success carriers");
 function def(s,n){const lines=s.split("\n"),start=lines.findIndex(l=>l.startsWith("def "+n+"("));check(start>=0,"function present "+n);let end=start+1;while(end<lines.length&&!/^(def |class )/.test(lines[end]))end++;return lines.slice(start,end).join("\n").replace(/\s+$/,"");}
 for(const n of ["emit","exact_regular_bytes"])check(def(printer,n)===def(raw("hosted/history/rank_diagnostics/print_retained_diagnostics.py"),n),"unchanged diagnostic byte helper "+n);
 check(host.stdout_diagnostic.fixed_paths===23&&host.stdout_diagnostic.sha256===F["hosted/print_retained_diagnostics.py"].sha256&&host.stdout_diagnostic.maximum_file_bytes===2097152&&host.stdout_diagnostic.maximum_total_bytes===8388608&&host.stdout_diagnostic.chunk_bytes===3072,"bounded diagnostic contract");
 check(workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write")&&workflow.match(/if: always\(\)/g).length===2&&workflow.includes('python3 -B -E "$PACKAGE/run_first_compile.py"')&&workflow.includes('python3 -B -E "$PACKAGE/print_retained_diagnostics.py"'),"read-only hosted permissions and always retained diagnostics");
 const parentRestorer=raw("hosted/history/original_hosted_first_compile/restore_inputs.py");check(raw("hosted/restore_inputs.py")===parentRestorer.split("profile_reach_depth/first_compile").join("profile_reach_depth/compile_repair_0001"),"restoration only changes owned output root");
 const newRuntime=root+"profile_reach_depth/compile_repair_0001/hosted_runtime/";check(!req.destinations.some(r=>r.path.startsWith(newRuntime)),"fresh runtime READY cannot collide with original requirements");
 return {schema:"p196-depth-repair-independent-source-and-metadata-checks-v1",status:"PASS",checks:checks.length,check_labels:checks,exact_derivatives:summaries,raw_files:Object.keys(F).length,compile_files:107,hosted_files:120,preserved_parent_files:{compile:77,hosted:82},accepted_dependencies:79,closure:80,protected_paths:819,prospective_compile_protections:820,distinct_payloads:542,diagnostic_fixed_paths:23,original_failure_preserved:true,unbound_final_reviews:true,execution:{source_strings_and_JSON_only:true,compiler:0,checker:0,restorer:0,AST:0,proof_replays:0,controls:0,workflow_activations:0}};
}