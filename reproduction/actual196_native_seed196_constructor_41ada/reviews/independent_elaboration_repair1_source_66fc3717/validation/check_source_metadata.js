
const {files:F,prior:P,config:C,commit,directory}=input,checks=[];
const canonical=x=>JSON.stringify(H.canonical(x));
function check(name,pass){checks.push({name,pass:!!pass});}
function eq(n,a,b){check(n,canonical(a)===canonical(b));}
function id(n,s,p){const a=H.identity(s);for(const k of ["bytes","sha256","git_blob"])eq(n+"."+k,a[k],p[k]);}
function count(s,t){if(!t)throw Error("empty token");return s.split(t).length-1;}
const M=F.manifest.obj,Q=F.request.obj,D=F["exact_derivation.json"].obj,old=F["history/original_failed_source.lean.txt"].raw,cur=F.source.raw;
const I=F["import_inventory.json"].obj,OI=F["history/original_import_inventory.json"].obj,E=F["endpoint_plan.json"].obj,OE=F["history/original_endpoint_plan.json"].obj,U=F["unchanged_mathematics.json"].obj;
const failed=F["original_evidence/failure_verification.json"].obj,R=F["original_evidence/compile_receipt.json"].obj,resolution=F["failure_resolution.json"].obj;
eq("commit",commit.sha,C.commit);eq("parent",commit.parents.map(x=>x.sha),[D.original_failure_commit]);
eq("tree",commit.tree.sha,"1e392a542f72e508234bb6d6f72e9fdef9c6d025");
id("manifest",F.manifest.raw,Q.source_manifest);id("source",cur,Q.source);id("original_source",old,Q.original_source);
const rows={};
for(const d of directory){const p=d.path.slice(C.prefix.length+1);if(d.type==="file")rows[p]={sha:d.sha,size:d.size,mode:"100644"};else{const t=F["tree:"+p].obj;eq("tree_id."+p,t.sha,d.sha);eq("tree_complete."+p,t.truncated,false);for(const r of t.tree.filter(x=>x.type==="blob"))rows[p+"/"+r.path]=r;}}
eq("paths",Object.keys(rows).sort(),[...Object.keys(M.files),"source_manifest.json","review_request.json"].sort());
for(const[p,pin]of Object.entries(M.files)){id("raw."+p,F[p].raw,pin);eq("path_blob."+p,rows[p].sha,pin.git_blob);eq("path_size."+p,rows[p].size,pin.bytes);eq("mode."+p,rows[p].mode,"100644");}
for(const[p,f]of [["source_manifest.json",F.manifest],["review_request.json",F.request]]){eq("path_blob."+p,rows[p].sha,f.id.git_blob);eq("path_size."+p,rows[p].size,f.id.bytes);}
eq("operations",D.edits.length,5);eq("declared_operations",D.operations,5);eq("substitutions",D.edits.reduce((a,e)=>a+e.occurrences,0),7);eq("declared_substitutions",D.substitutions,7);
let forward=old;D.edits.forEach((e,i)=>{eq("forward_count."+i,count(forward,e.before),e.occurrences);forward=forward.split(e.before).join(e.after);});eq("forward_exact",forward,cur);
let inverse=cur;[...D.edits].reverse().forEach((e,i)=>{eq("inverse_count."+i,count(inverse,e.after),e.occurrences);inverse=inverse.split(e.after).join(e.before);});eq("inverse_exact",inverse,old);
eq("all_definitions_and_prelude_unchanged",cur.slice(0,cur.indexOf("private theorem orderedPairs_ne")),old.slice(0,old.indexOf("private theorem orderedPairs_ne")));
const defs=[...cur.matchAll(/^def (\w+)/gm)].map(m=>m[1]),pub=[...cur.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
eq("definition_names",defs,[...old.matchAll(/^def (\w+)/gm)].map(m=>m[1]));eq("definition_count",defs.length,9);
eq("public_names",pub,["constructor196_facts_sound","constructor196_rules_checked","constructor196_relabel","constructor196_same_assignment"]);
function statement(s,n){const a=s.indexOf("theorem "+n+" "),b=s.indexOf(":= by",a);if(a<0||b<0)throw Error(n);return s.slice(a,b).trim();}
for(const e of U.endpoints){const n=e.endpoint.split(".").pop();eq("statement_unchanged."+n,statement(cur,n),statement(old,n));eq("statement_record."+n,statement(cur,n),e.statement);id("statement_hash."+n,e.statement,e);}
function block(s,n){const a=s.search(new RegExp("^(?:private )?theorem "+n+"\\b","m"));if(a<0)throw Error(n);const r=s.slice(a),e=r.slice(1).search(/\n(?=(?:private )?theorem |\/--|#print axioms|end Agent)/);return e<0?r:r.slice(0,e+1);}
for(const n of ["orderedPairs_ne","oneHotRules_property","constructor196_facts_sound","constructorRules_holds","constructor196_same_assignment"])eq("unchanged_body."+n,block(cur,n),block(old,n));
eq("imports_text",cur.split("\n").filter(l=>l.startsWith("import ")),["import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"]);
eq("options",cur.split("\n").filter(l=>l.startsWith("set_option ")),old.split("\n").filter(l=>l.startsWith("set_option ")));
check("no_unproved_terms",!/\b(?:sorry|admit|axiom)\b/.test(cur));check("no_execution",!/^#(?:eval|reduce)|\b(?:unsafe|native_decide|run_tac)\b/m.test(cur));
eq("print_names",[...cur.matchAll(/^#print axioms (\w+)$/gm)].map(m=>m[1]),pub);
eq("imports_rows",I.modules,OI.modules);eq("imports_count",I.modules.length,30);eq("imports_unique",new Set(I.modules.map(m=>m.module)).size,30);
eq("imports_accepted",I.accepted_import_module_count,30);eq("closure",I.target_closure_module_count,31);eq("imports_pending",I.pending_import_modules,[]);
eq("source_header_hash",I.source_sha256,Q.source.sha256);eq("source_header_bytes",I.source_bytes,14445);eq("available_pairs",I.available_accepted_source_object_pairs,30);
const map=Object.fromEntries(I.modules.map(m=>[m.module,m])),seen=new Set();
function visit(n){if(seen.has(n))return;check("dependency_present."+n,!!map[n]);if(!map[n])return;seen.add(n);map[n].direct_p196_imports.forEach(visit);}
I.direct_p196_imports.forEach(visit);eq("transitive_closure",[...seen].sort(),Object.keys(map).sort());
function originalPath(p){return "/workspace/scratch/41adaf5a294f/"+(p.startsWith("lean/")?"anchored_successor_normalization/native/"+p:p);}
for(const m of I.modules){check("source_locator."+m.module,m.source==="lean/"+m.module.replaceAll(".","/")+".lean"||m.source==="anchored_successor_normalization/native/lean/"+m.module.replaceAll(".","/")+".lean");check("object_locator."+m.module,m.object==="lean/"+m.module.replaceAll(".","/")+".olean"||m.object==="anchored_successor_normalization/native/lean/"+m.module.replaceAll(".","/")+".olean");eq("original_source_pin."+m.module,R.protected_inputs_before[originalPath(m.source)],m.source_sha256);eq("original_object_pin."+m.module,R.protected_inputs_before[originalPath(m.object)],m.object_sha256);}
eq("endpoints",E.endpoints,OE.endpoints);eq("endpoint_count",E.endpoint_count,4);eq("endpoint_source",E.source_sha256,Q.source.sha256);eq("endpoint_bytes",E.source_bytes,14445);
for(const k of ["observed_axiom_sets","strict_compile_receipt","object_sha256","official_receipt","full_acceptance"])eq("endpoint_null."+k,E[k],null);
eq("semantic_contract_unchanged",F["semantic_contract.json"].raw,P["semantic_contract.json"].raw);
const S=F["semantic_contract.json"].obj;
for(const k of ["same_dfa","same_rc_relation","same_input_collector_x","same_label","same_pool_ids","independent_numeric_and_rule_constructions"])eq("semantics."+k,S[k],true);
eq("same_assignment",S.same_assignment,"truthAssignment (Meaning M rc x) ∘ label");eq("blocks",S.ordered_blocks.length,7);eq("fresh_ids",S.fresh_ids,0);eq("renumbered_ids",S.renumbered_ids,0);eq("rc_not_replaced",S.rc_replaced_by_reach,false);
check("partial_builder_scope",S.not_claimed.includes("Whole original/current native CNF coverage"));check("no_CutSupport_inference",S.not_claimed.includes("CutSupport of any arbitrary or overmarked Rc relation"));
eq("receipt_status",R.status,"COMPILER_ERROR");eq("receipt_exit",R.returncode,1);eq("receipt_source",R.source_sha256,Q.original_source.sha256);eq("receipt_log",R.compiler_log_sha256,Q.original_compiler_log.sha256);
eq("receipt_maps",R.protected_inputs_before,R.protected_inputs_after);eq("receipt_map_count",Object.keys(R.protected_inputs_before).length,68);eq("receipt_unchanged",R.protected_inputs_unchanged,true);
eq("receipt_no_official",R.official_replay,false);eq("receipt_no_old_build",R.old_import_build,false);eq("time_limit",R.timeout_seconds,60);eq("memory_limit",R.virtual_memory_limit_bytes,8589934592);
eq("compiler_flags",R.command.slice(1,4),["-j1","-s262144","-DwarningAsError=true"]);eq("compiler_identity",R.compiler_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
const lines=[...F["original_evidence/compiler.log"].raw.matchAll(/Seed196Constructor\.lean:(\d+):\d+: error:/g)].map(m=>Number(m[1]));
eq("eight_error_lines",lines,[159,163,226,230,243,250,260,271]);eq("edit_error_coverage",[...new Set(D.edits.flatMap(e=>e.errors))].sort((a,b)=>a-b),[...lines].sort((a,b)=>a-b));
eq("failure_error_count",failed.compiler_errors,8);eq("failure_no_object",resolution.original_successful_object,false);eq("failure_accepted_endpoints",failed.accepted_endpoints,0);eq("failure_FULL",failed.FULL,false);eq("failure_official",failed.official_replays,0);
eq("intake_closed",failed.original_intake.closed,true);eq("intake_log1",failed.original_intake.log_reads,1);eq("intake_decode1",failed.original_intake.decoder_calls,1);eq("intake_archive0",failed.original_intake.artifact_reads,0);
eq("sorryAx_rejected",failed.axiom_print_sorryAx_rejected,true);eq("original_run",failed.run,51898448789);eq("original_job",failed.job,160456022199);eq("original_head",failed.source_commit,"25ec4e016a203ad96254b12afb32f836992ee3a5");
for(const[role,pin]of [["compiler_stage_log",Q.original_compiler_log],["compiler_stage_receipt",Q.original_compile_receipt],["compiler_stage_source_snapshot",Q.original_source]]){const row=failed.raw_files.find(r=>r.role===role);for(const k of ["git_blob","sha256","bytes"])eq("custody."+role+"."+k,row[k],pin[k]);}
for(const[k,p]of [["endpoint_plan","endpoint_plan.json"],["import_inventory","import_inventory.json"],["semantic_contract","semantic_contract.json"],["derivation","exact_derivation.json"],["original_failure","original_evidence/failure_verification.json"],["original_compile_receipt","original_evidence/compile_receipt.json"],["original_compiler_log","original_evidence/compiler.log"]])id("request."+k,F[p].raw,Q[k]);
const api=[
["append_assoc",P["lean419_ListBasic.lean.txt"].raw,"theorem append_assoc (as bs cs : List α) : (as ++ bs) ++ cs = as ++ (bs ++ cs)"],
["decide_eq_true_eq",P["lean419_SimpLemmas.lean.txt"].raw,"theorem decide_eq_true_eq [Decidable p] : (decide p = true) = p"],
["comp_def",F["reference/lean419_Init_Core.lean.txt"].raw,"theorem Function.comp_def {α β δ} (f : β → δ) (g : α → β) : f ∘ g = fun x => f (g x) := rfl"],
["map_flatMap",F["reference/lean419_ListLemmas.lean.txt"].raw,"theorem map_flatMap {f : β → γ} {g : α → List β} :\n    ∀ {l : List α}, (l.flatMap g).map f = l.flatMap fun a => (g a).map f"],
["CNF.relabel",F["reference/lean419_CNF_Relabel.lean.txt"].raw,"def relabel (r : α → β) (f : CNF α) : CNF β := f.map (Clause.relabel r)"],
["Clause.relabel",F["reference/lean419_CNF_Relabel.lean.txt"].raw,"def relabel (r : α → β) (c : Clause α) : Clause β := c.map (fun (i, n) => (r i, n))"],
["eval_relabel",F["reference/lean419_CNF_Relabel.lean.txt"].raw,"theorem eval_relabel (r : α → β) (a : β → Bool) (f : CNF α) :\n    (relabel r f).eval a = f.eval (a ∘ r)"],
["dDistinct",F["reference/ClauseRules.lean.txt"].raw,"| .dDistinct _ _ b c => decide (b ≠ c)"],
["sDistinct",F["reference/ClauseRules.lean.txt"].raw,"| .sDistinct _ a b => decide (a ≠ b)"]];
for(const[n,s,t]of api)check("pinned_api."+n,s.includes(t));
eq("association_site",count(cur,"simp only [List.append_assoc] at hr"),1);
eq("hbc_site",count(cur,"simpa only [Rule.check, decide_eq_true_eq] using hbc"),1);
eq("hab_site",count(cur,"simpa only [Rule.check, decide_eq_true_eq] using hab"),1);
eq("comp_def_sites",count(cur,"Function.comp_def"),3);eq("old_comp_apply_sites",count(cur,"Function.comp_apply"),0);
check("explicit_CNF_flatMap",cur.includes("Std.Sat.CNF.relabel label (xs.flatMap f) =\n      xs.flatMap fun a => Std.Sat.CNF.relabel label (f a) :=\n  List.map_flatMap"));
const record=F["source_record.json"].obj;
for(const k of ["source_api_review","actual_compile_receipt","actual_object","actual_official_receipt"])eq("record_null."+k,record[k],null);
eq("record_inert",record.execution_authorized,false);eq("record_status",record.status,"CHANGED_SOURCE_UNCOMPILED");
const failures=checks.filter(x=>!x.pass);
return {schema:"p196-independent-constructor-elaboration-repair-metadata-v1",status:failures.length?"FAIL_METADATA_REVIEW":"PASS_METADATA_REVIEW",reviewed_commit:C.commit,checks,failures,summary:{checks:checks.length,failed:failures.length,subject_paths:24,operations:5,substitutions:7,original_errors:8,public_statements:4,definitions:9,imports:30,closure:31,subject_calls:0,compiler_calls:0,original_intake_calls:0}};
