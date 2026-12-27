function checkEightIndependent(I,H){
"use strict";
const checks=[], eq=(a,b)=>stable(a)===stable(b);
function stable(v){return Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);}
function check(id,pass,detail){if(checks.some(x=>x.id===id))throw Error("Duplicate check "+id);checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
const B=n=>I.files[n].body,J=n=>JSON.parse(B(n)),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
function blocks(s){const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]));}
function method(s,n){const a=s.indexOf("    def "+n+"("),b=s.indexOf("\n    def ",a+1);if(a<0)throw Error(n);return s.slice(a,b<0?undefined:b);}
const prefix=I.prefix,core=I.core_metadata,parent=I.parent_metadata,tree=I.core_path.tree.tree,prior=I.parent_path.tree.tree;
const leaves=new Map(tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),old=new Map(prior.filter(e=>e.type==="blob").map(e=>[e.path,e]));
check("actual-original-core",core.sha===I.original_core&&core.tree.sha===I.core_path.chain[0].tree.sha&&eq(core.parents.map(x=>x.sha),[parent.sha])&&parent.sha===I.source_parent);
check("complete-actual-trees",I.core_path.tree.truncated===false&&I.parent_path.tree.truncated===false);
for(const [name,path]of [["core",I.core_path],["parent",I.parent_path]]){
 let root=name==="core"?core.tree.sha:parent.tree.sha;
 for(const [i,s]of path.chain.entries()){check("actual-path:"+name+":"+i,s.tree.sha===root&&s.entry.path===prefix.split("/")[i]&&s.entry.mode==="040000"&&s.entry.type==="tree"&&s.tree.tree.some(x=>eq(x,s.entry)));root=s.entry.sha;}
}
for(let i=0;i<I.core_path.chain.length;i++){const a=I.core_path.chain[i],b=I.parent_path.chain[i],name=prefix.split("/")[i];check("no-outside-prefix-change:"+i,eq(a.tree.tree.filter(x=>x.path!==name),b.tree.tree.filter(x=>x.path!==name)));}
const added=[...leaves.keys()].filter(p=>!old.has(p)),modified=[...leaves.keys()].filter(p=>old.has(p)&&old.get(p).sha!==leaves.get(p).sha),removed=[...old.keys()].filter(p=>!leaves.has(p));
check("exact-original-core-delta",added.length===194&&eq(modified,["READINESS.json"])&&removed.length===0);
check("manifest122-texts",I.manifest.text_files.length===121&&pin(I.manifest_body,I.manifest_pin));
for(const e of I.manifest.text_files){const rel=e.path.slice(prefix.length+1),leaf=leaves.get(rel);check("current-text-leaf:"+rel,e.path.startsWith(prefix+"/")&&leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===e.git_blob&&leaf.size===e.bytes);if(I.files[rel])check("complete-current-body:"+rel,pin(B(rel),e));else check("complete-input-part-read:"+rel,eq(I.completed_input_part_pins[rel],{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));}
check("45-returned-parts",Object.keys(I.completed_input_part_pins).length===45);
check("whole-author-reproduction",I.author_reproduction.status==="PASS"&&I.author_reproduction.checks_passed===624&&I.author_reproduction.checks_failed===0&&I.author_reproduction.boundary_models===38&&I.author_reproduction.generated_files===68&&I.author_reproduction.python_executions===0&&I.author_reproduction.lean_executions===0);
const controller=B("prepare_eight_union93_gate.py"),workflow=B("research-serotine95-eight-exterior-union93.yml.txt"),delta=J("CONTROL_DELTA.json");
let c=I.baseline.controller,w=I.baseline.workflow;
for(const f of delta.frames){const t=f.file.endsWith(".py")?c:w;check("forward-frame:"+f.id,t.split(f.before).length===2);const next=t.replace(f.before,f.after);if(f.file.endsWith(".py"))c=next;else w=next;}
check("whole-runtime-forward",c===controller&&w===workflow&&delta.frames.length===22);
for(const f of delta.frames.slice().reverse()){const t=f.file.endsWith(".py")?c:w;check("inverse-frame:"+f.id,t.split(f.after).length===2);const next=t.replace(f.after,f.before);if(f.file.endsWith(".py"))c=next;else w=next;}
check("whole-runtime-inverse",c===I.baseline.controller&&w===I.baseline.workflow);
const cb=blocks(controller),bb=blocks(I.baseline.controller),changed=Object.keys(bb).filter(n=>cb[n]!==bb[n]);
check("five-changed-blocks",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate"])&&eq(Object.keys(cb),Object.keys(bb)));
for(const n of Object.keys(bb).filter(n=>!changed.includes(n)))check("unchanged-controller:"+n,cb[n]===bb[n]);
for(const n of ["sources","objects","require_integrity","direct_dependencies","stage"])check("unchanged-native-method:"+n,method(cb.NativeGate,n)===method(bb.NativeGate,n));
for(const n of ["restore_original_members.py","restore_union91.py","original_provider.py","PROVIDER_UNION.json"])check("unchanged91-component:"+n,B(n)===I.baseline.support[n]);
for(const n of ["restore_existing_git2.py","git_origin_cache.py","PROVIDER_UNION93.json","EXTRA_PROVIDER_RESTORATION_PLAN.json","scope.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"])check("unchanged-sealed-preparation:"+n,pin(B(n),I.preparation_pins[n]));
for(const b of I.baseline_parent_body_bindings)check("actual-baseline-body:"+b.rel,b.pass&&b.leaf.mode==="100644"&&b.pin.git_blob===b.leaf.sha&&b.pin.bytes===b.leaf.size);
const scope=J("scope.json"),base=J("PROVIDER_UNION.json"),union=J("PROVIDER_UNION93.json"),project=J("PROJECT_CLOSURE.json"),plan=J("EXTRA_PROVIDER_RESTORATION_PLAN.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),inventory=J("FULL_TYPE_INVENTORY.json"),full=J("FULL_PUBLIC_TYPES.json"),schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
check("fixed8-full8-24-provider93",scope.new_module_count===8&&scope.new_endpoint_count===8&&scope.new_native_stages===24&&scope.old_module_count===93&&scope.provider_union_count===93&&scope.legacy_module_count===6&&scope.legacy_graft_count===111);
check("inactive-null-controls",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
check("fixed-owned-branch",scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&controller.includes('BRANCH="'+scope.activation_branch+'"')&&workflow.includes("branches: ["+scope.activation_branch+"]"));
check("original-future-fields-null",["accepted_nine_result","retirement_commit","activation_base","current_root_control","current_independent_control"].every(k=>J("READINESS.json")[k]===null));
check("no-old-execution-authority",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
check("exact-descriptor",H(stable(scope.targets)).sha256===contract.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
check("24-role-contract",Object.keys(contract.roles).length===24&&contract.required_report_schema==="p196-eight-exterior-union93-control-review-v1");
for(const [role,p]of Object.entries(contract.roles)){const n=p.path.slice(prefix.length+1);check("current-role:"+role,p.path.startsWith(prefix+"/")&&I.files[n]&&pin(B(n),p)&&cb.bind_control_review.includes('"'+role+'": "'+n+'"'));}
check("current-distinct-control-guards",cb.bind_control_review.includes('review["reviewed_commit"]==scope["source_commit"]')&&cb.bind_control_review.includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()')&&cb.preflight.includes("len(reviewers)==len(set(reviewers))==2"));
check("fixed-five-freeze-fields",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&controller.includes('FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}'));
check("base91-preserved",base.provider_count===91&&union.provider_count===93&&eq(union.providers.slice(0,91),base.providers)&&eq(union.order.slice(0,91),base.order));
check("extra-two-exact",eq(union.order.slice(91),["P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile"])&&eq(plan.providers.map(p=>p.module),union.order.slice(91)));
check("base-foundation-overlap",base.providers.filter(r=>r.restoration==="carrier85").length===85&&base.providers.filter(r=>r.restoration==="old6").length===5&&base.providers.filter(r=>r.restoration==="received1912").length===1);
check("101-project-order",eq(project.project_order,[...union.order,...scope.targets.map(t=>t.module)])&&project.old_module_count===93&&project.new_module_count===8);
check("complete-old-provider-rows",eq(project.old_modules,union.providers.map(r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]])))));
const seen=new Set();
for(const row of [...project.old_modules,...project.new_modules]){const deps=row.imports.filter(x=>x.startsWith("P196."));check("dependency-closure:"+row.module,!seen.has(row.module)&&deps.every(x=>seen.has(x))&&eq(project.project_edges[row.module],deps));seen.add(row.module);}
check("no-unselected-node",seen.size===101&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);

check("fixed-source-review-schemas",eq(schemas.allowed,["p196-independent-source-api-review-v1","p196-genuine-source-api-review-v1"])&&eq(schemas.per_module,Object.fromEntries(scope.targets.map(t=>[t.module,t.source_review_schema]))));
const cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),binding=J("ORIGIN_CACHE_BINDING.json"),address=new Map();
check("197-address46-origin16-opaque",cache.entries.length===197&&Object.keys(cache.original_api_commits).length===46&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===16);
check("actual-snapshot",eq(binding.snapshot_actual_metadata,I.snapshot_metadata)&&binding.snapshot_commit===I.snapshot_metadata.sha&&binding.snapshot_tree===I.snapshot_metadata.tree.sha);
check("current-cache-subtree",tree.find(e=>e.path==="origin-cache").sha===binding.snapshot_cache_tree);
const safePath=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!/[\\:\0\r\n]/.test(p)&&p.split("/").every(s=>s&&s!=="."&&s!==".."&&s!==".git");
for(const e of cache.entries){
 const key=e.original_commit+"\0"+e.original_path,origin=cache.original_api_commits[e.original_commit],parts=e.original_path.split("/");
 let valid=origin&&origin.sha===e.original_commit&&origin.tree.sha===e.original_root_tree&&safePath(e.original_path)&&e.original_path_chain.length===parts.length,root=e.original_root_tree;
 for(let i=0;i<parts.length;i++){const s=e.original_path_chain[i];valid=valid&&s.parent_tree_sha===root&&s.path===parts[i];if(i+1<parts.length){valid=valid&&s.mode==="040000"&&s.type==="tree";root=s.sha;}else valid=valid&&s.type==="blob"&&s.mode==="100644"&&s.sha===e.expected.git_blob_sha1&&s.size===e.expected.bytes&&["path","mode","type","sha","size"].every(k=>s[k]===e.original_leaf[k]);}
 const leaf=leaves.get(e.cache_path.slice(prefix.length+1));
 check("exact-original-cache-address:"+e.original_commit+":"+e.original_path,valid&&!address.has(key)&&e.cache_path===binding.cache_prefix+"/"+e.original_commit+"/"+e.original_path&&leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes);address.set(key,e);
}
check("no-historical-cache-fetch",binding.historical_git_fetches===0&&binding.original_endpoint_requests===0&&binding.opaque_payloads_read_during_preparation===0&&!/\bgit\([^\n]*"fetch"/.test(B("git_origin_cache.py")));
for(const [i,t]of scope.targets.entries()){
 const source=B(t.source_path.slice(prefix.length+1)),audit=B(t.audit_path.slice(prefix.length+1)),review=JSON.parse(B(t.original_source_review.local_file));
 const decls=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...audit.matchAll(/^example\b/gm)];
 const types=Object.fromEntries(decls.map(m=>[t.module+"."+m[1],source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)).trim()]));
 const expanded=Object.fromEntries(examples.map((m,n)=>[t.endpoints[n],audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)).trim()]));
 check("source-import-order:"+i,eq(source.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),t.imports)&&eq(audit.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),[t.module]));
 check("full-actual-type:"+i,t.endpoints.length===1&&examples.length===1&&eq(Object.keys(types),t.endpoints)&&eq(types,expanded)&&eq(types,review.full_public_types)&&eq(expanded,review.full_expanded_types)&&eq(types,inventory.modules[i].full_public_types)&&t.endpoints.every(e=>full[e]===types[e]));
 check("current-genuine-source-binding:"+i,review.schema===schemas.per_module[t.module]&&review.schema===t.source_review_schema&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_origin_commit&&review.native_acceptance===false&&eq(review.blockers,[])&&review.checks_failed===0&&review.full_expanded_audit_matches_public_type_byte_for_byte===true&&review.module===t.module&&eq(review.endpoints,t.endpoints));
 for(const role of ["source","audit"]){
  const s=role==="source"?source:audit,e=address.get(t[role+"_origin_commit"]+"\0"+t[role+"_origin_path"]),p=H(s),r=review[role];
  check("literal-source-audit-authority:"+i+":"+role,p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"]&&r.commit===t[role+"_origin_commit"]&&r.path===t[role+"_origin_path"]&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob&&e&&e.expected.git_blob_sha1===p.git_blob);
 }
 const rp=t.original_source_review,re=address.get(rp.commit+"\0"+rp.path);
 check("exact-genuine-review-address:"+i,pin(B(rp.local_file),rp)&&re&&re.expected.git_blob_sha1===rp.git_blob);
 const prints=[...source.matchAll(/^#print axioms (.+)$/gm)],ns=source.indexOf("namespace "+t.module+"\n"),end=source.lastIndexOf("end "+t.module);
 check("namespace-resolved-axiom-print:"+i,prints.length===1&&prints.every(x=>x.index>ns&&x.index<end)&&eq(prints.map(x=>x[1]),t.source_axiom_commands)&&eq(prints.map(x=>x[1].includes(".")?x[1]:t.module+"."+x[1]),t.endpoints)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 const endpoint=t.endpoints[0],term=audit.slice(audit.indexOf(":=",examples[0].index)+2).replace(/^\s*#print axioms[^\n]*$/gm,"").trim().replace(/^by\s+exact\s+/,""),call=term.split(/\s+/),count=inventory.modules[i].explicit_argument_counts[endpoint];
 check("full-explicit-caller-vector:"+i,call.length===count+1&&(call[0]===endpoint||call[0]===endpoint.split(".").pop()),{count});
}
check("eight-full-endpoints",Object.keys(full).length===8&&inventory.full_endpoint_count===8&&inventory.modules.length===8);
const baseBy=Object.fromEntries(base.providers.map(r=>[r.module,r])),allowed=["Classical.choice","Quot.sound","propext"],memberRoles=["source","object","audit","accepted_record","dependency_context","run_identity","artifact_bindings","compile_receipt","replay_receipt","audit_receipt"];
for(const p of plan.providers){
 const records=I.extra_members[p.module],txt=r=>records[r].body,record=JSON.parse(txt("accepted_record")),dep=JSON.parse(txt("dependency_context")),identity=JSON.parse(txt("run_identity")),art=JSON.parse(txt("artifact_bindings"));
 check("extra-ten-original-roles:"+p.module,eq(Object.keys(p.members).sort(),memberRoles.slice().sort())&&Object.keys(records).length===9&&p.accepted_key===null&&p.production_intake_performed_by_this_preparation===false);
 let total=0;
 for(const [role,o]of Object.entries(p.members)){
  const e=address.get(o.commit+"\0"+o.path),cap=role==="object"?2097152:1048576;total+=o.bytes;
  check("extra-complete-member-binding:"+p.module+":"+role,o.commit===p.carrier_commit&&o.bytes>0&&o.bytes<=cap&&e&&eq({bytes:e.expected.bytes,sha256:e.expected.sha256,git_blob:e.expected.git_blob_sha1},{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob})&&(role==="object"?e.content_kind==="opaque_binary":pin(txt(role),o)));
  if(role!=="artifact_bindings")check("extra-original-artifact-leaf:"+p.module+":"+role,eq(art.files[o.original_member],{bytes:o.bytes,sha256:o.sha256}));
 }
 check("extra-member-cap:"+p.module,total<=8388608);
 check("extra-accepted-authority:"+p.module,eq(record,p.accepted_record)&&record.status==="STANDALONE_ACCEPTED_MODULE"&&record.module===p.module&&record.explicit_imported_types===2&&record.endpoints.length===2&&record.canonical_replay_key===null&&record.trace===null&&record.canonical_verifier_invoked===false&&record.ledger_written===false&&record.old_module_builds===0&&record.old_module_replays===0);
 check("extra-accepted-source-object:"+p.module,record.source_bytes===p.members.source.bytes&&record.source_sha256===p.members.source.sha256&&eq(record.object,{bytes:p.members.object.bytes,sha256:p.members.object.sha256}));
 check("extra-official-runtime-context:"+p.module,eq(dep,p.dependency_context)&&H(txt("dependency_context")).sha256===record.dependency_context_sha256&&dep.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&dep.head===record.source_commit&&dep.mode==="standalone"&&dep.old_builds===0&&dep.old_replays===0&&dep.new_tool_builds===0&&dep.toolchain.checker.sha256===record.checker.sha256&&record.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&dep.toolchain.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 check("extra-original-run-identity:"+p.module,eq(identity,p.run_identity)&&identity.source_commit===record.source_commit&&identity.github_run_attempt==="1"&&identity.github_job==="standalone"&&identity.mode==="standalone"&&art.head===record.source_commit&&art.mode==="standalone");
 check("extra-original-axiom-set:"+p.module,eq(Object.keys(record.observed_axioms).sort(),record.endpoints.slice().sort())&&Object.values(record.observed_axioms).every(v=>v.every(x=>allowed.includes(x))));
 const imports=txt("source").split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 check("extra-literal-source-imports:"+p.module,eq(imports,p.imports)&&imports.every(x=>!!baseBy[x]));
 for(const d of imports)for(const role of ["source","object"])check("extra-accepted-direct-dependency:"+p.module+":"+d+":"+role,eq(dep.dependencies[d][role],{bytes:baseBy[d][role].bytes,sha256:baseBy[d][role].sha256}));
 check("extra-three-original-stages:"+p.module,record.stage_receipts.length===3&&eq(record.stage_receipts.map(r=>r.name.split("-")[1]),["compile","replay","audit"]));
 for(const r of record.stage_receipts){const kind=r.name.split("-")[1],role=kind+"_receipt",raw=txt(role),s=JSON.parse(raw);
  check("extra-original-stage-status:"+p.module+":"+kind,r.status==="PASS"&&H(raw).sha256===r.sha256&&p.members[role].original_member==="stages/"+r.name+".json"&&s.status==="PASS"&&s.module===p.module&&s.kind===kind&&s.returncode===0&&s.failure===null&&s.timed_out===false&&s.interrupted===false&&s.warning_seen===false);
  const runtime=s.cwd.replace(/\/context$/, "/runtime-extraction/runtime"), flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const selectedPath=p.module.replaceAll(".","/"),expectedCommand=kind==="compile"?[runtime+"/toolchain/bin/lean",...flags,"-o",selectedPath+".olean",selectedPath+".lean"]:kind==="replay"?[runtime+"/checker/.lake/build/bin/lean4checker","-v",p.module]:[runtime+"/toolchain/bin/lean",...flags,p.module.includes("SevenSix")?"ImportedAudit4.lean":"ImportedAudit6.lean"];
  check("extra-original-stage-command-resource:"+p.module+":"+kind,eq(s.command,expectedCommand)&&s.environment.LEAN_PATH===s.cwd&&s.environment.LEAN_SYSROOT===runtime+"/toolchain"&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>s.environment[k]==="1")&&s.address_space_limit_bytes===8589934592&&eq(s.cpu_affinity,[0]));
  check("extra-original-stage-invariance:"+p.module+":"+kind,s.dependency_context_sha256===record.dependency_context_sha256&&eq(s.source_hashes_before,s.source_hashes_after)&&s.source_hashes_after[p.module]===record.source_sha256&&eq(s.object_hashes_after[p.module],record.object)&&(kind==="compile"?s.object_hashes_before[p.module]===null:eq(s.object_hashes_before,s.object_hashes_after))&&eq(Object.keys(s.direct_dependency_bindings).sort(),imports.slice().sort())&&imports.every(d=>eq(s.direct_dependency_bindings[d],{bytes:baseBy[d].object.bytes,sha256:baseBy[d].object.sha256})));
 }
}

check("extra-total-selected-byte-cap",plan.providers.reduce((n,p)=>n+Object.values(p.members).reduce((a,r)=>a+r.bytes,0),0)===2435433&&2435433<=8388608);
const guards=[
 ["base-before-extra",cb.prepare.indexOf('restoration["source_object_files"]==182')<cb.prepare.indexOf("extra_result=restore_existing_git2.restore(")],
 ["extra-before-runtime",cb.prepare.indexOf("assert len(old)==93")<cb.prepare.indexOf("runtime_root=provider.restore_runtime")],
 ["both-restoration-results-to-context",cb.NativeGate.includes('for result in (restored_result,extra_result):')&&cb.NativeGate.includes('item[role]==self.bound["dependencies"][module][role]')],
 ["extra-flat-eight-fields",['"source_bytes"','"source_sha256"','"object_bytes"','"object_sha256"','"imports"','"restoration"','"accepted_key"','"acceptance_kind"'].every(x=>cb.prepare.slice(cb.prepare.indexOf('old[module]={'),cb.prepare.indexOf("assert canonical_json")).includes(x))],
 ["original91-map-preserved",cb.prepare.includes('canonical_json({m:old[m] for m in EXPECTED_BASE_MODULES})==base_old')],
 ["separate91-and93-results",cb.NativeGate.includes('restored_result["provider_count"]==91')&&cb.NativeGate.includes('extra_result["provider_count"]==93')&&cb.NativeGate.includes('self.bound["source_object_files"]==186')],
 ["new-import-only-after-audit",method(cb.NativeGate,"direct_dependencies").includes('assert module in self.accepted')&&method(cb.NativeGate,"execute").indexOf('self.stage(index,"audit",target)')<method(cb.NativeGate,"execute").indexOf("self.accepted[module]=accepted")],
 ["strict-flags",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')],
 ["resource-bound",controller.includes("CAP=8*1024**3")&&controller.includes("BUDGET=1200")&&cb.native_limits.includes("len(os.sched_getaffinity(0))==1")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 1200")],
 ["official-same-object-stages",method(cb.NativeGate,"stage").includes('command=[self.checker,"-v",module]')&&method(cb.NativeGate,"stage").includes('assert after_object==before_object')&&method(cb.NativeGate,"execute").includes('assert audit_axioms==compile_axioms')],
 ["clean-new-objects",cb.prepare.includes('assert not source.with_suffix(".olean").exists()')&&cb.NativeGate.includes('assert all(not (CONTEXT/module_path(m,".olean")).exists() for m in EXPECTED_MODULES)')],
 ["exact24-stage-acceptance",cb.NativeGate.includes('len(self.receipts)==24 and len(self.accepted)==8')&&cb.NativeGate.includes('"native_processes":24')],
 ["token-not-in-native-environment",!cb.NativeGate.slice(cb.NativeGate.indexOf("self.env="),cb.NativeGate.indexOf("self.produced={}")).includes("GITHUB_TOKEN")],
 ["readonly-workflow-permissions",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!workflow.includes("contents: write")],
 ["shallow-checkout",workflow.includes("fetch-depth: 2")],
 ["failure-evidence-preserved",workflow.includes("if: always()")&&cb.main.includes('record("phase-"+command+"-failure.json"')],
 ["no-original-extra-fetch",!/\b(?:subprocess|urllib|requests|zipfile|tarfile)\b/.test(B("restore_existing_git2.py"))&&B("restore_existing_git2.py").includes("data = cache.read(origin, cap)")],
 ["fixed-extra-caps",B("restore_existing_git2.py").includes("MAX_OBJECT_BYTES = 2097152")&&B("restore_existing_git2.py").includes("MAX_METADATA_BYTES = 1048576")&&B("restore_existing_git2.py").includes("MAX_TOTAL_BYTES = 8388608")],
 ["no-extra-overwrite-symlink",B("restore_existing_git2.py").includes('with path.open("xb")')&&B("restore_existing_git2.py").includes('not any(p.is_symlink() for p in path.parents)')&&B("restore_existing_git2.py").includes('not path.exists() and not path.is_symlink()')],
 ["extra-duplicate-json-rejected",B("restore_existing_git2.py").includes('object_pairs_hook=no_duplicates')&&B("restore_existing_git2.py").includes('key not in result')],
 ["no-new-canonical-authority",cb.NativeGate.includes('"trace":None,"canonical_replay_key":None')&&cb.NativeGate.includes('"canonical_verifier_invoked":False,"ledger_written":False')],
 ["current-activation-only",cb.preflight.includes('os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&cb.preflight.includes('os.environ.get("GITHUB_EVENT_NAME")=="push"')&&cb.preflight.includes('git("merge-base","--is-ancestor",base,"HEAD")')&&cb.preflight.includes('git("diff","--exit-code",base,"--","lean","tools")')],
 ["unselected-workflows-rejected",cb.preflight.includes('allowed_workflows={"research-serotine95-eight-exterior-union93.yml","research-serotine95-metadata.yml"}')&&cb.preflight.includes('all(p.name in allowed_workflows')],
 ["future-provider-state-not-guessed",J("READINESS.json").extra2_production_intake_performed===false&&scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING"]
];
for(const [id,pass]of guards)check("runtime-integration-guard:"+id,pass);
for(const g of I.manifest.grafts){const leaf=leaves.get(g.path.slice(prefix.length+1));check("old111-metadata:"+g.path,leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===g.git_blob&&leaf.size===g.bytes);}
check("old111-count",I.manifest.grafts.length===111);
check("zero-review-execution",Object.values(I.operations).every(x=>x===0));
if(I.current_binding){
 const b=I.current_binding;
 check("actual-current-core-binding",b.authenticated===true&&b.contract.reviewed_commit===b.reviewed_core&&b.metadata.sha===b.reviewed_core);
 check("same-current24-role-identities",eq(b.contract.roles,contract.roles));
 check("same-current-runtime-source-audits",b.same_runtime_and_source_audit_bytes===true);
 check("current-no-activation",b.scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>b.scope[k]===null));
}
return {schema:"p196-eight-independent-runtime-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
qualification:"Independent exact-byte, actual metadata, acceptance/interface and runtime-source inspection. No Python, Lean, proof replay, original endpoint, log-body, opaque payload or ref action.",
python_executions:0,lean_executions:0,accepted_proof_replays:0,original_endpoint_requests:0,original_log_reads:0,opaque_payload_reads:0,ref_mutations:0};
}

function checkEightCurrent(I,H){
"use strict";
const historical=checkEightIndependent(I,H),C=I.current_runtime;
if(!C)throw Error("Current immutable source binding is required");
const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
const eq=(a,b)=>stable(a)===stable(b),checks=historical.checks.filter(x=>!x.id.startsWith("namespace-resolved-axiom-print:"));
const add=(id,p,detail)=>{if(checks.some(x=>x.id===id))throw Error("Duplicate current check "+id);checks.push({id,pass:!!p,...(detail===undefined?{}:{detail})});};
const B=n=>C.files[n].body,J=n=>JSON.parse(B(n)),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const oldController=I.files["prepare_eight_union93_gate.py"].body,newController=B("prepare_eight_union93_gate.py");
const oldContract=JSON.parse(I.files["CONTROL_REVIEW_CONTRACT.json"].body),contract=C.bound_contract,scope=JSON.parse(I.files["scope.json"].body);
const oldMap=new Map(I.core_path.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
const currentMap=new Map(C.core_path.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
const receivingMap=new Map(C.receiving_path.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
add("historical-location-failure-preserved",historical.checks_failed===1&&eq(historical.checks.filter(x=>!x.pass).map(x=>x.id),["namespace-resolved-axiom-print:1"]));
add("actual-current-core",C.core_metadata.sha==="6a75c278f5e925a08b96111c39a5306c848df290"&&C.core_metadata.tree.sha==="70d305fc6d75619b79ebae861a5345ecf6df3b03"&&eq(C.core_metadata.parents.map(p=>p.sha),[C.receiving_metadata.sha]));
add("actual-linear-receiving",C.receiving_metadata.sha==="be9312192aa22d8d585fcb2799b84fcbc2405632"&&eq(C.receiving_metadata.parents.map(p=>p.sha),[C.retirement_metadata.sha])&&C.retirement_metadata.sha==="5a2b96755fdc58cdb1c65b619d804e2217eb6b10");
for(const [label,path,meta]of [["current",C.core_path,C.core_metadata],["receiving",C.receiving_path,C.receiving_metadata],["retirement",C.retirement_path,C.retirement_metadata]]){
 let root=meta.tree.sha;
 for(const [i,s]of path.chain.entries()){
  if(label==="retirement"&&i===2){add("retirement-checkpoints-tree",s.tree.sha===root);break;}
  add("current-actual-path:"+label+":"+i,s.tree.sha===root&&s.entry.mode==="040000"&&s.entry.type==="tree"&&s.tree.tree.some(e=>eq(e,s.entry)));root=s.entry.sha;
 }
 if(path.tree)add("current-complete-prefix-tree:"+label,path.tree.sha===root&&path.tree.truncated===false);
}
for(let i=0;i<3;i++){
 const cur=C.core_path.chain[i],rec=C.receiving_path.chain[i],ret=C.retirement_path.chain[i],segment=I.prefix.split("/")[i];
 add("correction-no-outside-prefix:"+i,eq(cur.tree.tree.filter(e=>e.path!==segment),rec.tree.tree.filter(e=>e.path!==segment)));
 add("receiving-no-outside-prefix:"+i,eq(rec.tree.tree.filter(e=>e.path!==segment),ret.tree.tree.filter(e=>e.path!==segment)));
}
add("receiving-prefix-was-absent",!C.retirement_path.chain[2].tree.tree.some(e=>e.path===I.prefix.split("/").at(-1)));
const receivingQualification=J("runtime_receiving/RECEIVING_QUALIFICATION.json");
add("whole-prepared-subtree-preserved",receivingQualification.all_previous_subtree_entries.every(e=>C.receiving_path.tree.tree.some(v=>v.path===e.path&&v.mode===e.mode&&v.type===e.type&&v.sha===e.sha&&v.size===e.size)));
add("original-core-leaves-preserved-except-bound-documents",Array.from(oldMap.values()).filter(e=>!["CONTROL_REVIEW_CONTRACT.json","READINESS.json"].includes(e.path)).every(e=>receivingMap.get(e.path)?.sha===e.sha));
add("no-fictional-offline-final",receivingQualification.standalone_author_final_commit===null&&receivingQualification.whole_nine_accepted===false);
const delta={added:[...currentMap.keys()].filter(p=>!receivingMap.has(p)),modified:[...currentMap.keys()].filter(p=>receivingMap.has(p)&&currentMap.get(p).sha!==receivingMap.get(p).sha),removed:[...receivingMap.keys()].filter(p=>!currentMap.has(p))};
add("exact-correction-delta",delta.added.length===18&&delta.modified.length===7&&delta.removed.length===0&&eq(delta,C.actual_correction_delta));
add("only-runtime-file-corrected",eq(delta.modified.filter(n=>/\.(?:py|yml|txt)$/.test(n)),["prepare_eight_union93_gate.py"]));
const revision=J("runtime_namespace_revision/REVISION_DELTA.json"),frame=revision.runtime_frame;
add("current-exact-whole-frame",oldController.split(frame.before).length===2&&oldController.replace(frame.before,frame.after)===newController&&newController.split(frame.after).length===2&&newController.replace(frame.after,frame.before)===oldController);
add("exact53byte-correction",H(newController).bytes-H(oldController).bytes===53&&pin(newController,revision.runtime_after)&&pin(oldController,revision.runtime_before));
function blocks(s){const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b[^\n]*\n/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]));}
const before=blocks(oldController),after=blocks(newController);
add("only-preflight-callable-changed",eq(Object.keys(before),Object.keys(after))&&eq(Object.keys(before).filter(n=>before[n]!==after[n]),["preflight"]));
for(const n of Object.keys(before).filter(n=>n!=="preflight"))add("current-literal-callable:"+n,before[n]===after[n]);


let frameController=I.baseline.controller,frameWorkflow=I.baseline.workflow;
const currentDelta=J("CONTROL_DELTA.json");
for(const f of currentDelta.frames){const body=f.file.endsWith(".py")?frameController:frameWorkflow;add("current-forward-frame:"+f.id,body.split(f.before).length===2);if(f.file.endsWith(".py"))frameController=body.replace(f.before,f.after);else frameWorkflow=body.replace(f.before,f.after);}
add("current-whole-frame-controller-and-workflow",frameController===newController&&frameWorkflow===I.files["research-serotine95-eight-exterior-union93.yml.txt"].body&&currentDelta.frames.length===22);
for(const f of currentDelta.frames.slice().reverse()){const body=f.file.endsWith(".py")?frameController:frameWorkflow;add("current-inverse-frame:"+f.id,body.split(f.after).length===2);if(f.file.endsWith(".py"))frameController=body.replace(f.after,f.before);else frameWorkflow=body.replace(f.after,f.before);}
add("current-whole-inverse-to-baseline",frameController===I.baseline.controller&&frameWorkflow===I.baseline.workflow);
add("actual-prior-result-subtree",C.retirement_path.chain[2].tree.tree.find(e=>e.path==="nine-source-union91-result-52115152059")?.sha===C.preceding_result_tree.sha);
const expectedFrame="            if command in target[\"endpoints\"]:\n                resolved.append(command)\n            else:\n                assert re.fullmatch(r\"[A-Za-z_][A-Za-z0-9_]*\",command)\n                assert namespace_start < match.start() < namespace_end\n                resolved.append(target[\"module\"]+\".\"+command)\n";
add("actual-command-resolution-frame",after.preflight.includes(expectedFrame)&&after.preflight.includes('assert resolved==target["source_axiom_resolved_endpoints"]==target["endpoints"]')&&after.preflight.includes('assert len(commands)==len(target["endpoints"])'));
function resolve(command,pos,start,end,module,endpoints){
 if(endpoints.includes(command))return command;
 if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(command)||!(start<pos&&pos<end))return null;
 const resolved=module+"."+command;return endpoints.includes(resolved)?resolved:null;
}
for(const [i,t]of scope.targets.entries()){
 const src=I.files[t.source_path.slice(I.prefix.length+1)].body,ns=src.indexOf("namespace "+t.module+"\n"),end=src.lastIndexOf("end "+t.module),prints=[...src.matchAll(/^#print axioms (.+)$/gm)];
 const got=prints.map(m=>resolve(m[1],m.index,ns,end,t.module,t.endpoints));
 add("current-source-print-resolution:"+i,eq(got,t.endpoints)&&eq(prints.map(m=>m[1]),t.source_axiom_commands)&&prints.length===t.endpoints.length);
 if(i===1)add("exact-current-counterexample-resolution",ns===706&&end===4717&&prints[0].index===4795&&got[0]===t.endpoints[0]&&prints[0].index>end);
 for(const r of ["source","audit"]){const p=t[r+"_path"].slice(I.prefix.length+1),leaf=currentMap.get(p);add("current-unchanged-"+r+":"+i,leaf&&leaf.sha===t[r+"_git_blob"]&&leaf.size===t[r+"_bytes"]);}
 const rp=t.original_source_review;add("current-unchanged-source-review:"+i,currentMap.get(rp.local_file)?.sha===rp.git_blob);
}
const endpoint=scope.targets[1].endpoints[0],module=scope.targets[1].module,bare=endpoint.split(".").at(-1);
const cases=[
 ["qualified-after",endpoint,110,true],["qualified-before",endpoint,1,true],["qualified-inside",endpoint,50,true],
 ["bare-inside",bare,50,true],["bare-after",bare,110,false],["bare-before",bare,1,false],["bare-start",bare,10,false],["bare-end",bare,100,false],
 ["foreign-qualified","Foreign."+bare,110,false],["wrong-bare","missing_endpoint",50,false],["qualified-suffix",endpoint+"_x",110,false],
 ["leading-space"," "+endpoint,110,false],["trailing-space",endpoint+" ",110,false],["empty","",50,false],["numeric-bare","1bad",50,false],["dotted-relative","Other."+bare,50,false]
];
for(const [name,command,pos,want]of cases)add("current-namespace-boundary:"+name,(resolve(command,pos,10,100,module,[endpoint])!==null)===want);
const currentManifest=C.manifest;
add("155-current-texts",currentManifest.text_files.length===154&&pin(C.manifest_body,C.manifest_pin));
for(const p of currentManifest.text_files){const rel=p.path.slice(I.prefix.length+1),leaf=currentMap.get(rel),r=C.completed_file_pins[rel];add("current-manifest-leaf:"+rel,leaf&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes&&eq(r,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
add("current155-full-read",Object.keys(C.completed_file_pins).length===155);
add("unchanged-current-caches",C.core_path.tree.tree.find(e=>e.path==="origin-cache")?.sha==="76b1baf4b026875506c41e878287587f2f87e1f3");
for(const [role,old]of Object.entries(oldContract.roles)){
 const current=contract.roles[role],rel=current.path.slice(I.prefix.length+1),leaf=currentMap.get(rel);
 add("current24-role:"+role,leaf&&leaf.sha===current.git_blob&&leaf.size===current.bytes&&(role==="controller"?pin(newController,current):eq(current,old)));
}
add("actual24-current-contract",contract.reviewed_commit===C.core_metadata.sha&&contract.source_identity_binding_pending===false&&Object.keys(contract.roles).length===24&&contract.required_report_schema==="p196-eight-exterior-union93-control-review-v1");
add("fixed-contract-literals",eq(contract.required_literals,oldContract.required_literals)&&eq(contract.freeze_fields,oldContract.freeze_fields)&&contract.target_descriptor_sha256===oldContract.target_descriptor_sha256);
const partial=J("runtime_receiving/PRECEDING_NINE_PARTIAL_ACCEPTANCES.json"),access=J("runtime_receiving/PRECEDING_NINE_ORIGINAL_ACCESS.json");
for(const [local,orig]of [["PRECEDING_NINE_PARTIAL_ACCEPTANCES.json","VERIFIED_PARTIAL_ACCEPTANCES.json"],["PRECEDING_NINE_ORIGINAL_ACCESS.json","ORIGINAL_ACCESS.json"]]){
 const body=B("runtime_receiving/"+local),leaf=C.preceding_result_tree.tree.find(e=>e.path===orig);add("actual-prior-result-leaf:"+local,leaf&&pin(body,{bytes:leaf.size,git_blob:leaf.sha,sha256:H(body).sha256}));
}
add("preceding-native-partition",partial.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&partial.checks_passed===414&&partial.checks_failed===0&&partial.partition.accepted.length===3&&partial.partition.failed.length===1&&partial.partition.unattempted.length===5&&partial.partition.incomplete_unaccepted.length===0);
add("preceding-native-identity",partial.identity.run_id===52115152059&&partial.identity.job_id===161146927915&&partial.identity.run_attempt===1&&partial.identity.head==="be21d39b4d0f935d5e909067bb3ea81df7b7e809");
add("prior-original-custody-retained",access.original_terminal.state==="CLOSED_SPENT1"&&access.original_terminal.requests===1&&access.saved_parser.state==="CLOSED_SPENT1"&&access.archive_requests===0);
add("prior-accepted-three-outside-eight",partial.partition.accepted.every(m=>!scope.targets.some(t=>t.module===m))&&eq(contract.actual_preceding_nine_result.partition,partial.partition)&&contract.actual_preceding_nine_result.commit===C.retirement_metadata.sha);
add("current-candidate-inactive",pin(I.files["scope.json"].body,{bytes:currentMap.get("scope.json").size,sha256:H(I.files["scope.json"].body).sha256,git_blob:currentMap.get("scope.json").sha})&&scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
add("current-author-reproduction-separate",C.namespace_reproduction.result.current_checks===103&&C.namespace_reproduction.result.current_failed===0&&C.namespace_reproduction.result.namespace_models===16&&C.namespace_reproduction.result.historical_reconstructed_runtime===624&&C.namespace_reproduction.result.historical_reconstructed_binding===38&&C.receiving_reproduction.result.checks_passed===21&&C.receiving_reproduction.result.checks_failed===0);
add("no-current-native-claim",contract.current_approval===false&&J("READINESS.json").extra2_production_intake_performed===false&&J("READINESS.json").accepted_nine_result===null);

if(C.binding){
 const b=C.binding;
 add("actual-current-bound-child",b.metadata.sha===b.commit&&eq(b.metadata.parents.map(p=>p.sha),[C.core_metadata.sha])&&b.path.chain[0].tree.sha===b.metadata.tree.sha);
 for(let i=0;i<b.path.chain.length;i++){
  const step=b.path.chain[i];add("bound-path-chain:"+i,step.tree.tree.some(e=>eq(e,step.entry))&&(i===0||step.tree.sha===b.path.chain[i-1].entry.sha));
  const segment=I.prefix.split("/")[i];add("bound-no-outside-prefix:"+i,eq(step.tree.tree.filter(e=>e.path!==segment),C.core_path.chain[i].tree.tree.filter(e=>e.path!==segment)));
 }
 const bm=new Map(b.path.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 for(const [role,p]of Object.entries(contract.roles)){const rel=p.path.slice(I.prefix.length+1);add("bound-role-unchanged:"+role,bm.get(rel)?.sha===p.git_blob);}
 add("bound-contract-complete",b.contract_body===JSON.stringify(contract,null,2)+"\n"&&bm.get("CONTROL_REVIEW_CONTRACT.json")?.sha===H(b.contract_body).git_blob);
 const bc={added:[...bm.keys()].filter(p=>!currentMap.has(p)),modified:[...bm.keys()].filter(p=>currentMap.has(p)&&currentMap.get(p).sha!==bm.get(p).sha),removed:[...currentMap.keys()].filter(p=>!bm.has(p))};
 add("exact-binding-delta",bc.added.length===8&&eq(bc.modified,["CONTROL_REVIEW_CONTRACT.json","READINESS.json"])&&bc.removed.length===0&&eq(bc,b.actual_delta));
 add("binding-no-runtime-or-source-edit",Array.from(currentMap.values()).filter(e=>!["CONTROL_REVIEW_CONTRACT.json","READINESS.json"].includes(e.path)).every(e=>bm.get(e.path)?.sha===e.sha));
 const unbound=JSON.parse(C.files["CONTROL_REVIEW_CONTRACT.json"].body),expected=JSON.parse(JSON.stringify(unbound));expected.reviewed_commit=C.core_metadata.sha;expected.source_identity_binding_pending=false;
 add("only-two-contract-identity-fields",eq(expected,contract));
 for(const p of b.complete_new_files){const leaf=bm.get(p.path);add("whole-bound-file:"+p.path,leaf&&leaf.sha===p.pin.git_blob&&leaf.size===p.pin.bytes&&pin(p.body,p.pin));}
 add("ten-whole-bound-versions",b.complete_new_files.length===10);
}else add("actual-bound-child-required",false);
return {schema:"p196-eight-independent-current-runtime-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,historical_original_runtime:{status:historical.status,checks_passed:historical.checks_passed,checks_failed:historical.checks_failed,unresolved_at_that_snapshot:historical.checks.filter(x=>!x.pass),current_namespace_tests_replace_historical_location_tests:true},qualification:"Current source/control inspection with exact equality for inherited code. Author reproductions and earlier controls remain separately identified. No Python, Lean, original endpoint, original log body, opaque payload, proof replay, native or ref action.",python_executions:0,lean_executions:0,original_endpoint_requests:0,original_log_reads:0,opaque_payload_reads:0,accepted_proof_replays:0,native_processes:0,ref_mutations:0};
}

