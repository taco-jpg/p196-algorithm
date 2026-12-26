#!/usr/bin/env node
"use strict";
/* Independent DATA-only review: no project, controller, helper, AST, native,
   model, network, or ref operation. Only exact text and metadata are inspected. */
const fs=require("fs"),path=require("path"),crypto=require("crypto"),vm=require("vm");
const [root,rowFile,gitFile,out]=process.argv.slice(2);
if(!out)throw Error("Usage: node INDEPENDENT_DATA_CHECKER.cjs PACKET ROWS GIT_CONTEXT OUTPUT");
const checks=[];
function check(id,pass){checks.push({id,pass:!!pass});}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
const eq=(a,b)=>canon(a)===canon(b),sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function pin(s){const b=Buffer.isBuffer(s)?s:Buffer.from(s);return{bytes:b.length,sha256:sha(b),git_blob_sha1:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),mode:"100644"};}
function treeHash(entries){const a=entries.slice().sort((x,y)=>Buffer.compare(Buffer.from(x.path+(x.type==="tree"?"/":"")),Buffer.from(y.path+(y.type==="tree"?"/":""))));const b=Buffer.concat(a.map(e=>Buffer.concat([Buffer.from((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"),Buffer.from(e.sha,"hex")])));return crypto.createHash("sha1").update(Buffer.from("tree "+b.length+"\0")).update(b).digest("hex");}
function tree(rows){const top=new Map(),trees=[];for(const r of rows){let n=top;const parts=r.path.split("/");for(const k of parts.slice(0,-1)){if(!n.has(k))n.set(k,new Map());n=n.get(k);if(!(n instanceof Map))throw Error("Tree collision");}if(n.has(parts.at(-1)))throw Error("Duplicate tree path");n.set(parts.at(-1),r);}function walk(n,p){const es=[];for(const[k,v]of n)es.push(v instanceof Map?{path:k,type:"tree",mode:"040000",sha:walk(v,p?p+"/"+k:k)}:{path:k,type:"blob",mode:v.mode,sha:v.git_blob_sha1,size:v.bytes});const sha=treeHash(es);trees.push({path:p,sha,entries:es});return sha;}return{sha:walk(top,""),trees,blob_count:rows.length,tree_count:trees.length};}
function text(p){const b=fs.readFileSync(p),s=b.toString("utf8");if(!Buffer.from(s).equals(b))throw Error("Invalid UTF8");return s;}
const recipe=JSON.parse(text(path.join(root,"ALIAS_DATA_INPUT_RECIPE.json"))),f={},whole=[];
for(const p of recipe.whole_text_paths){if(p.includes("TRANSFER_PRIVATE")||p.split("/").includes(".."))throw Error("Unsafe path");const q=path.join(root,p),st=fs.lstatSync(q);check("regular/"+p,st.isFile()&&!st.isSymbolicLink());f[p]=text(q);whole.push({path:p,...pin(f[p])});}
const j=p=>JSON.parse(f[p]),rows=JSON.parse(text(rowFile)).sort((a,b)=>a.path.localeCompare(b.path)),by=new Map(rows.map(r=>[r.path,r])),G=JSON.parse(text(gitFile)),C=G.candidate;
const p=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),oldp=j("prior/alias_failed_f4/gate_pins.json"),oldreview=j("prior/alias_failed_f4/INDEPENDENT_CONTROL_REVIEW.json"),built=tree(rows);
const scope={accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
const id=r=>r&&({mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
check("actual_commit",G.raw_commit.sha===C.commit&&G.raw_commit.tree.sha===C.tree&&eq(G.raw_commit.parents.map(x=>x.sha),[C.parent]));
check("actual3013_packet_tree",built.sha===C.packet&&G.actual_packet.sha===C.packet&&!G.actual_packet.truncated&&built.blob_count===3013&&built.tree_count===597&&G.actual_packet.recursive_entries===3609);
check("canonical_actual_rows",sha(Buffer.from(canon(rows)))===G.actual_rows_canonical_sha256);
check("exact_counts",rows.length===3013&&by.size===3013&&Object.keys(p.files).length===3012&&req.immutable_approval_count===3011);
check("exact251_recipe",whole.length===251&&eq(recipe.whole_text_paths,["gate_pins.json",...Object.keys(f).sort().filter(x=>x!=="gate_pins.json")]));
for(const r of rows){check("git_row/"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(r.sha256)&&!r.path.includes("TRANSFER_PRIVATE")&&!r.path.split("/").includes(".."));check("pin/"+r.path,r.path==="gate_pins.json"?eq(pin(f[r.path]),id(r)):p.files[r.path]===r.sha256);}
for(const r of whole)check("whole_body/"+r.path,eq(r,by.get(r.path)));
check("exact_pin_set",eq(Object.keys(p.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
for(const[level,child]of [["root","research"],["research","checkpoints"],["checkpoints",C.root.split("/").at(-1)]]){
 const a=G.spine[level].parent,b=G.spine[level].current,strip=x=>x.tree.filter(e=>e.path!==child).map(({path,mode,type,sha,size})=>({path,mode,type,sha,size}));
 check("raw_parent_tree/"+level,treeHash(a.tree)===a.sha&&!a.truncated);check("raw_current_tree/"+level,treeHash(b.tree)===b.sha&&!b.truncated);check("outside_root_exact/"+level,eq(strip(a),strip(b)));
}
check("exact3013_additions",!G.spine.checkpoints.parent.tree.some(x=>x.path===C.root.split("/").at(-1))&&G.spine.checkpoints.current.tree.find(x=>x.path===C.root.split("/").at(-1)).sha===C.packet);
check("active_workflows_unchanged",eq(G.spine.root.current.tree.find(x=>x.path===".github"),G.spine.root.parent.tree.find(x=>x.path===".github")));
check("disabled_scope_resources",p.enabled===false&&p.schema==="p196-r64-eight18-alias-repair-native-v1"&&p.activation_blockers.length>0&&eq(p.new_scope,scope)&&eq(p.limits,limits));
check("pending_review_not_approval",j("INDEPENDENT_CONTROL_REVIEW.json").approved===false&&j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW");
check("required_review",req.required_approval_status==="PASS_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE");
check("exact_descriptor",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===p.files["INDEPENDENT_CONTROL_REVIEW.json"]);
const claim=j("ACTUAL_NATIVE_CLAIM.json");check("genuine_dedicated_task_f1",eq(claim.task,{taskId:"p196-r64-eight18-alias-repair-native-48-4-4",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798323615720,status:"active",resultEventId:null,updatedAt:1798322715720}));
check("snapshot_not_live_authority",claim.snapshot_not_live_lease_assertion&&claim.native_authorization===false&&claim.activation_delegated===false&&p.native_task_fence===1);
const oldRows=j("ACTUAL_F4_BASELINE_ROWS.json").rows,old=new Map(oldRows.map(x=>[x.path,x])),pres=j("ACTUAL_F4_BASELINE_PRESERVATION.json");
check("actual2824_baseline",oldRows.length===2824&&tree(oldRows).sha===C.baseline_packet&&G.baseline_raw_commit.sha===C.baseline_commit&&G.actual_baseline_packet.sha===C.baseline_packet&&!G.actual_baseline_packet.truncated);
check("genuine_old_pins",pin(f["prior/alias_failed_f4/gate_pins.json"]).sha256==="dcfca3ac81a87094c61e91cb22b49f89103b3796a0c5ab69c9a29021fe4d072a"&&oldp.enabled===true&&oldp.native_task_fence===4);
check("genuine_old_review",pin(f["prior/alias_failed_f4/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="ee58d413e23bec7ad50527c3eb47d7fc4f79913195c4a5956f70208ac2bded72"&&oldreview.candidate.commit==="d4e9f6e93a3b504acc4a2858faa5f21bd08464d2"&&oldreview.status==="PASS_EIGHT18_TWELFTH_FOURTEENTH_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE");
check("prior_whole_approval",eq(oldreview.approved_scope,scope)&&eq(oldreview.approved_limits,limits)&&eq(oldreview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldp.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
check("preservation_bijection",pres.files.length===2824&&new Set(pres.files.map(x=>x.original_path)).size===2824&&new Set(pres.files.map(x=>x.current_path)).size===2824);
for(const r of oldRows)check("old_pin/"+r.path,r.sha256===(r.path==="gate_pins.json"?pin(f["prior/alias_failed_f4/gate_pins.json"]).sha256:oldp.files[r.path]));
for(const r of pres.files)check("preserved/"+r.original_path,eq(id(r),id(old.get(r.original_path)))&&eq(id(by.get(r.current_path)),id(old.get(r.original_path)))&&(r.current_path===r.original_path||r.current_path==="prior/alias_failed_f4/"+r.original_path));
const modified=rows.filter(r=>old.has(r.path)&&!eq(id(r),id(old.get(r.path)))).map(r=>r.path).sort(),added=rows.filter(r=>!old.has(r.path)).map(r=>r.path),md=j("ALIAS_METADATA_DELTA.json");
check("exact25mods189adds",eq(md.modified_paths,modified)&&eq(md.added_paths,added)&&md.deleted_paths.length===0&&modified.length===25&&added.length===189);
const ex=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],bound=rows.filter(r=>!ex.includes(r.path));
for(const n of ["BODY_BINDINGS.json","SOURCE_MANIFEST.json"])check("manifest/"+n,eq(j(n).files,bound)&&eq(j(n).exclusions,ex));
const ctrl=f["run_gate.py"],wf=f["WORKFLOW.yml"],oldc=f["prior/alias_failed_f4/run_gate.py"],oldw=f["prior/alias_failed_f4/WORKFLOW.yml"];
for(const[k,current,prior,count]of [["CONTROLLER",ctrl,oldc,12],["WORKFLOW",wf,oldw,3]]){
 const d=j("ALIAS_"+k+"_DELTA.json");check(k+"_identity",eq(d.before,pin(prior))&&eq(d.after,pin(current))&&d.groups.length===count);let a=prior,b=current;
 for(const g of d.groups){check(k+"_forward/"+g.label,a.split(g.before).length-1===g.occurrences);a=a.split(g.before).join(g.after);}
 for(const g of d.groups.slice().reverse()){check(k+"_inverse/"+g.label,b.split(g.after).length-1===g.occurrences);b=b.split(g.after).join(g.before);}
 check(k+"_whole_inverse",a===current&&b===prior);
}
const cf=j("ALIAS_CONFIG_DELTA.json"),strip=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=="files"));let revert=JSON.parse(JSON.stringify(strip(p)));
check("11configgroups",cf.groups.length===11&&eq(cf.before,strip(oldp))&&eq(cf.after,revert));for(const g of cf.groups){check("config/"+g.field,eq(revert[g.field],g.after)&&eq(oldp[g.field],g.before));revert[g.field]=g.before;}check("config_whole_inverse",eq(revert,strip(oldp)));
function span(s,a,b){const i=s.indexOf(a),e=b?s.indexOf(b,i):s.length;if(i<0||e<=i)throw Error("Missing span");return s.slice(i,e);}
const native=span(ctrl,"        def stage(",'        need(len(record["targets"])'),rest=span(ctrl,"def bind_restored(");
check("unchanged3921_native",native===span(oldc,"        def stage(",'        need(len(record["targets"])')&&pin(native).bytes===3921&&pin(native).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
check("unchanged17170_restoration_main",rest===span(oldc,"def bind_restored(")&&pin(rest).bytes===17170&&pin(rest).sha256==="5f93fbb93fbac00bda2fed8d2077bbe3434be92484c08b0fc95e2703128329f9");
check("unchanged_accepted_authority_functions",span(ctrl,"def validate_reviewed_original46","def preflight(")===span(oldc,"def validate_reviewed_original46","def preflight("));
for(const n of req.approved_code_files)check("code/"+n,req.approved_code_sha256[n]===p.files[n]&&(n==="run_gate.py"||p.files[n]===oldreview.approved_code_sha256[n]));
check("18code_paths",req.approved_code_files.length===18&&new Set(req.approved_code_files).size===18&&eq(Object.keys(req.approved_code_sha256).sort(),req.approved_code_files.slice().sort()));
for(const n of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED48_HANDOFF.json","ACTUAL47_BASELINE_PRESERVATION.json","SOURCE_INPUT_INTERFACE.json","SEVEN_PROVIDER_ADAPTER.json","SEVEN_ACCEPTED_COMPONENT.json","SEVEN_DEPENDENCY_ADMISSION_RESOLUTION.json"])check("unchanged_operative/"+n,eq(id(by.get(n)),id(old.get(n))));
check("runtime5151",eq(p.runtime,oldp.runtime)&&p.runtime.actual_runtime_entry_count===5151&&p.runtime.inventory_entry_count===5145&&p.runtime.hydrator_parent_count===6);

const auth=JSON.parse(ctrl.match(/^EXACT_SOURCE_AUTHORITIES = (.+)$/m)[1]),ends=j("ENDPOINTS.json").endpoints,contracts=j("TARGET_CONTRACTS.json").targets,srcTargets=j("alias_source/TARGETS.json");
check("actual_controller_authorities",eq(auth,p.source_authorities));
for(let i=0;i<4;i++){
 const t=p.targets[i],a=auth[t.module],r=j(a.file),pub=j(a.public_file),e=ends[i],source=f[t.source_file],audit=f[t.audit_file],marker="theorem "+t.endpoints[0].split(".").at(-1),typ=source.split(marker)[1].split(" := by")[0],lit=audit.split("\nexample")[1].split(" :=")[0],tel=typ.split(" :\n")[0];
 check("source_order/"+i,t.module===srcTargets[i].module&&t.module===contracts[i].module&&e.module===t.module&&r.module===t.module&&r.endpoint===t.endpoints[0]&&t.endpoints.length===1&&a.review_commit==="9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2");
 check("genuine_schema/"+i,r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit==="06c137f97eb7fcbb8ae73628387175cebbdaa088"&&eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.native_acceptance===false&&r.control_approval===false&&r.static_verification.check_count===3126);
 check("capitalized_boundary/"+i,eq(r.current_accepted_boundary,{accepted_inputs:48,Seven_restore_only:true,pending_selected_targets:4,closure_nodes:52,project_edges:88,standard_edges:5}));
 check("source_hash/"+i,pin(source).bytes===t.source_bytes&&pin(source).sha256===t.source_sha256&&r.source.sha256===t.source_sha256&&pub.source.sha256===t.source_sha256&&source===f["alias_source/"+t.source_file]);
 check("audit_hash/"+i,pin(audit).bytes===t.audit_bytes&&pin(audit).sha256===t.audit_sha256&&r.audit.sha256===t.audit_sha256&&pub.audit.sha256===t.audit_sha256&&audit===f["alias_source/"+t.audit_file]);
 check("genuine_whole_review/"+i,f[a.file]===f["alias_source/reviews/"+srcTargets[i].name+"/INDEPENDENT_SOURCE_REVIEW.json"]&&pin(f[a.file]).bytes===a.bytes&&pin(f[a.file]).sha256===a.sha256&&pin(f[a.public_file]).sha256===a.public_sha256);
 check("complete_source_type/"+i,typ===r.complete_source_type&&typ===pub.complete_source_type&&typ===e.literal_type&&pin(typ).sha256===e.literal_type_sha256);
 check("complete_literal_type/"+i,lit===r.complete_literal_audit_type&&lit===pub.complete_literal_audit_type&&lit===e.audit_literal_type&&pin(lit).sha256===e.audit_literal_type_sha256);
 check("original17_14_five_LF/"+i,[r,pub,e].every(x=>x.original_binders===17&&x.original_premises===14&&x.conclusion_implications===5)&&tel===r.public_telescope&&tel===lit.split(" :\n")[0]&&typ.startsWith("\n")&&!typ.startsWith("\n\n")&&lit.startsWith("\n")&&!lit.startsWith("\n\n"));
 check("unchanged_audit/"+i,eq(id(by.get(t.audit_file)),id(old.get(t.audit_file))));
 const imp=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 check("exact_imports/"+i,eq(imp(source),t.source_imports)&&eq(imp(audit),[t.module])&&eq(t.audit_imports,[t.module]));
 check("actual_axiom_print_contract/"+i,prints(source).length===contracts[i].compile_print_axioms&&eq(prints(audit),t.endpoints)&&contracts[i].audit_print_axioms===1);
 if(i<2){const g=j("alias_source/SOURCE_DELTA.json").groups[i],o=f["prior/alias_failed_f4/"+t.source_file];check("only28_private_alias_bytes/"+i,o.split(g.old).length===2&&source.split(g.new).length===2&&o.replace(g.old,g.new)===source&&source.replace(g.new,g.old)===o&&g.new.replace("    change T B N 9 = _ at h\n","")===g.old&&pin(source).bytes-pin(o).bytes===28);}
 else check("unchanged_later_source/"+i,eq(id(by.get(t.source_file)),id(old.get(t.source_file))));
}
const imports=j("accepted_imports.json"),closure=j("EXACT_SOURCE_CLOSURE.json"),oldClosure=j("prior/alias_failed_f4/EXACT_SOURCE_CLOSURE.json");
check("same48_imports",imports.imports.length===48&&new Set(imports.imports.map(x=>x.module)).size===48&&eq(id(by.get("accepted_imports.json")),id(old.get("accepted_imports.json"))));
check("same52_88_5",closure.accepted_inputs===48&&closure.pending_inputs===0&&closure.new_modules===4&&closure.total_nodes===52&&closure.project_edges===88&&closure.standard_edges===5&&eq(closure.graph,oldClosure.graph));
const graph=closure.graph,active=new Set(),reached=new Set();
function visit(n){if(n==="Std")return;check("acyclic_reachable/"+n,!!graph[n]&&!active.has(n));if(!graph[n]||active.has(n)||reached.has(n))return;active.add(n);for(const x of graph[n])visit(x);active.delete(n);reached.add(n);}
for(const t of p.targets)visit(t.module);
check("no_extra_nodes",eq([...reached].sort(),Object.keys(graph).sort())&&reached.size===52);
const produced=new Set(imports.imports.map(x=>x.module));
for(const t of p.targets){check("sequential_import/"+t.module,!produced.has(t.module)&&t.source_imports.every(x=>x==="Std"||produced.has(x)));produced.add(t.module);}
check("Seven_restore_only",!p.targets.some(t=>t.module===imports.imports[47].module)&&j("accepted_seven/ROOT_NATIVE_ACCEPTANCE.json").accepted_modules===1&&j("accepted_seven/ROOT_NATIVE_ACCEPTANCE.json").accepted_endpoints===1);
for(const[meta,prefix,count,wanted]of [["ALIAS_SOURCE_BODY_BINDINGS.json","alias_source/",112,"2fe749139d122cdd57db87ee123197741da4e440"],["ALIAS_ROOT_AUTHENTICATION.json","alias_root_authentication/",5,"9a33a55f19eb27e972a6bc89336f0d29c53e9e14"],["ALIAS_ORIGINAL_FAILURE_BINDINGS.json","alias_original_failure/",19,"6a11bfa4137434486b692a7219b66cdd9c5e4831"]]){
 const m=j(meta);check("whole_graft/"+prefix,m.rows.length===count&&tree(m.rows).sha===wanted&&eq(m.rows.map(x=>prefix+x.path).sort(),rows.filter(x=>x.path.startsWith(prefix)).map(x=>x.path).sort()));
 for(const r of m.rows)check("graft_body/"+prefix+r.path,eq(id(r),id(by.get(prefix+r.path)))&&eq(id(pin(f[prefix+r.path])),id(r)));
}
check("actual_source_review_parent",G.source_review_raw_commit.sha==="9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2"&&eq(G.source_review_raw_commit.parents.map(x=>x.sha),["06c137f97eb7fcbb8ae73628387175cebbdaa088"]));
const fail=j("alias_original_failure/ROOT_ORIGINAL_FAILURE.json"),run=j("alias_original_failure/selected_originals/r64-eight18-twelfth-fourteenth-repair-native/evidence/run.json");
check("failed_original_not_accepted",fail.status==="ACTUAL_NATIVE_FAILURE_NO_NEW_ACCEPTANCE"&&fail.accepted_inputs_before===48&&fail.accepted_inputs_after===48&&fail.new_accepted_modules===0&&fail.actual_native_stages===1&&fail.actual_stage.returncode===1&&eq(fail.unattempted_targets,p.targets.slice(1).map(x=>x.module)));
check("actual_original_identity",eq(fail.original.original,{run:52013354734,job:160820633841,attempt:1,head:C.baseline_commit})&&G.failure_raw_commit.sha==="201c9cad459b43367f0020b63573d9ba64df5efb");
check("original_counters_preserved",fail.original.LOG===1&&fail.original.LOG_closed===true&&fail.original.ART===0);
check("original_zero_new_objects",run.status==="failed"&&run.native_launch_attempts===1&&run.native_processes_started===1&&run.targets.length===0&&run.stages.length===1&&eq(run.stages[0].postcheck.new_object_hashes,{}));
check("original48_runtime_guard",run.latest_postcheck.status==="passed"&&run.latest_postcheck.accepted_import_count===48&&run.latest_postcheck.actual_link_count===48&&run.latest_postcheck.runtime.actual_entries===5151&&run.latest_postcheck.runtime.status==="passed");
const readGuards=[
 ["strict_f1",'claim["fence"] == pins.get("native_task_fence") == 1'],
 ["complete_approval",'review.get("approved_immutable_input_sha256") == immutable'],
 ["no_source_acceptance",'source_review["native_acceptance"] is False'],
 ["pre_native_runtime",'record["runtime_inventory_before_native"] = helper.verify_runtime_inventory(*runtime_context)'],
 ["same_replay",'need(digest(obj) == same_hash, "Same-object replay identity changed")'],
 ["same_audit",'need(digest(obj) == same_hash, "Same-object imported audit identity changed")'],
 ["first_failure_stop",'raise RuntimeError("Actual stage failure: " + label)'],
 ["each_postcheck",'row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)'],
 ["exact12",'record["native_processes_started"] == 12 and record["native_launch_attempts"] == 12']
];for(const[n,s]of readGuards)check("actual_control_guard/"+n,ctrl.includes(s));
check("disabled_before_preflight",ctrl.indexOf('if pins.get("enabled") is not True:')<ctrl.indexOf("helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)"));
check("bootstrap_before_runtime",wf.indexOf(" --check")<wf.indexOf("- name: Restore the exact previously exported runtime")&&wf.indexOf(" --check")<wf.indexOf("object_preseed()"));
check("read_only_permissions_first_push",wf.includes("contents: read")&&wf.includes("actions: read")&&wf.includes("github.run_attempt == 1")&&wf.includes("cancel-in-progress: false")&&!wf.includes("contents: write"));
check("same_native_flags",ctrl.includes('"-DwarningAsError=true"')&&ctrl.includes('"-DautoImplicit=false"')&&ctrl.includes('"-DElab.async=false"')&&ctrl.includes('flags = ["-j1", "-s65536"'));
check("sealed_before_projection",wf.indexOf("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<wf.indexOf("# Read-only byte projection")&&wf.includes("'kind':'projection_error'"));
check("always_preservation_upload",wf.includes("- name: Preserve every actual input and diagnostic\n        if: always()")&&wf.includes("- uses: actions/upload-artifact@v4\n        if: always()"));
check("actual_retained_upload_label",wf.includes("name: f86-eight18-zero-tail-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}"));
const policy=j("OUTPUT_AND_PRESERVATION_POLICY.json"),em=j("PIN_EXPORT_DATA_MODEL.json"),omitted=rows.filter(x=>x.path!=="gate_pins.json"&&x.path.endsWith(".olean")).map(x=>x.path);
check("translated_export_rule",omitted.length===6&&eq(omitted,em.omitted_paths)&&em.present_pin_rows===3012-omitted.length&&em.all_pin_rows_checked===3012);
for(const n of omitted)check("old_object_omission/"+n,old.has(n)&&eq(id(old.get(n)),id(by.get(n))));
check("exact27_projection_16MiB",policy.projection_paths.length===27&&policy.projection_bound_bytes===16777216&&wf.includes("if total>16*1024*1024")&&wf.includes("timeout-minutes: 360"));
for(const t of p.targets){const pref="r64-eight18-alias-repair-native/";check("current_projected_source/"+t.module,wf.includes(JSON.stringify(pref+"lean/"+t.module.replaceAll(".","/")+".lean")+":"+JSON.stringify({bytes:t.source_bytes,sha256:t.source_sha256})));check("current_projected_audit/"+t.module,wf.includes(JSON.stringify(pref+"lean/Audits/"+t.module.split(".").at(-1)+".lean")+":"+JSON.stringify({bytes:t.audit_bytes,sha256:t.audit_sha256})));}
const fin=j("FINALIZATION_CONTRACT.json");
check("root_only_bounded_finalization",fin.status==="DISABLED_REQUIRES_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW"&&fin.roles.finalizer_activator_original_collector==="root"&&fin.allowed_root_finalization.active_workflow.includes("fence1")&&fin.allowed_root_finalization.gate_pins.includes("Every other change requires separately reviewed exact current successor"));
const prep=j("ALIAS_PREPARATION_HISTORY.json"),initial=j("author_history/initial_graft_sha256/ALIAS_DATA_CHECKS.json");
check("failed_preparation_preserved",initial.check_count===11875&&initial.failed.length===271&&prep.observations.some(x=>x.failed===271));
const H={utf8:s=>Array.from(Buffer.from(s)),sha1bytes:b=>crypto.createHash("sha1").update(Buffer.from(b)).digest("hex"),sha256bytes:b=>sha(Buffer.from(b)),fingerprint:pin,canon,hashEntries:es=>treeHash(es),buildGitTree:rs=>tree(rs)};
const author=vm.runInNewContext(f["ALIAS_DATA_CHECKER.js"]+";verifyAliasRepair48Gate;",Object.create(null),{timeout:10000});
const reproduced=author({files:f,rows},H),saved=j("ALIAS_DATA_CHECKS.json");
check("exact11887_author_report",reproduced.status==="PASS"&&reproduced.check_count===11887&&reproduced.failed.length===0&&eq(reproduced,saved));
const bad=checks.filter(x=>!x.pass),report={schema:1,status:bad.length?"FAIL":"PASS",check_count:checks.length,failed:bad,checks,candidate:C.commit,packet_tree:built.sha,whole_text_count:whole.length,whole_text_bytes:whole.reduce((a,b)=>a+b.bytes,0),actual_files:rows.length,remaining_historical_bodies_not_fresh_read:rows.length-whole.length,source_authority:"9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2",author_reproduction:{check_count:reproduced.check_count,failed:reproduced.failed.length,whole_report_exact:eq(reproduced,saved)},scope,limits,execution:{controller:0,project_helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0},native_acceptance:false};
fs.mkdirSync(out,{recursive:true});
fs.writeFileSync(path.join(out,"INDEPENDENT_DATA_CHECKS.json"),JSON.stringify(report,null,2)+"\n");
fs.writeFileSync(path.join(out,"REPRODUCED_AUTHOR_DATA_CHECKS.json"),JSON.stringify(reproduced,null,2)+"\n");
fs.writeFileSync(path.join(out,"INDEPENDENT_WHOLE_TEXT_BINDINGS.json"),JSON.stringify({schema:1,rows:whole},null,2)+"\n");
console.log(JSON.stringify({status:report.status,checks:report.check_count,failed:bad,author:report.author_reproduction,whole:whole.length,bytes:report.whole_text_bytes}));
process.exitCode=bad.length?1:0;
