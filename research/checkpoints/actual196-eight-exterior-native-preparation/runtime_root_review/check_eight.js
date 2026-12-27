function reviewEight(I,H){
const C=[],S=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(S).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+S(x[k])).join(",")+"}",E=(a,b)=>S(a)===S(b),ck=(id,p)=>C.push({id,pass:!!p}),has=(s,...a)=>a.every(x=>s.includes(x));
const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const B=(s,re)=>{const a=[...s.matchAll(re)],o={};a.forEach((m,i)=>o[m[1]]=s.slice(m.index,i+1<a.length?a[i+1].index:s.length));return o;},py=s=>B(s,/^(?:def|class) (\w+)\b/gm),met=s=>B(s,/^    def (\w+)\b/gm);
const frames=(s,fs,inv=false)=>{const a=s.split("\n");let c=0,o=[];for(const f of fs){const j=(inv?f.newStart:f.oldStart)-1,x=inv?f.new:f.old,y=inv?f.old:f.new;if(j<c||!E(a.slice(j,j+x.length),x))throw Error("Frame mismatch");o.push(...a.slice(c,j),...y);c=j+x.length;}o.push(...a.slice(c));return o.join("\n");};
const once=(s,a,b)=>{if(!a||s.split(a).length!==2)throw Error("Nonunique frame");return s.replace(a,b);};
const T=new Map(I.prefix_tree.tree.map(x=>[x.path,x])),leaf=p=>T.get(p.startsWith(I.prefix+"/")?p.slice(I.prefix.length+1):p),actual=(p,v)=>{const x=leaf(p);return x&&x.mode==="100644"&&x.type==="blob"&&x.sha===(v.git_blob||v.git_blob_sha1)&&x.size===v.bytes;};
ck("actual.core",I.current_core.sha==="6a75c278f5e925a08b96111c39a5306c848df290"&&I.current_core.tree.sha==="70d305fc6d75619b79ebae861a5345ecf6df3b03");
ck("actual.chain",E(I.current_core.parents.map(x=>x.sha),[I.receiving.sha])&&E(I.receiving.parents.map(x=>x.sha),[I.retirement.sha])&&I.retirement.sha==="5a2b96755fdc58cdb1c65b619d804e2217eb6b10");
ck("actual.prefix",I.prefix_actual.root_tree===I.current_core.tree.sha&&I.prefix_actual.leaf.sha===I.prefix_tree.sha&&!I.prefix_tree.truncated);
const mods=I.core_delta.filter(x=>x.before&&x.after),adds=I.core_delta.filter(x=>!x.before&&x.after);
ck("actual.delta",I.core_delta.length===25&&mods.length===7&&adds.length===18&&E(mods.map(x=>x.path).sort(),["AUTHOR_CHECKS.json","CONTROL_DELTA.json","CONTROL_REVIEW_CONTRACT.json","FUNCTION_BINDINGS.json","READINESS.json","RUNTIME_CORE_FILE_MANIFEST.json","prepare_eight_union93_gate.py"].sort())&&adds.every(x=>x.path.startsWith("runtime_namespace_revision/")));


ck("controller.namespace_inverse",once(I.draft_controller,I.namespace_frame.before,I.namespace_frame.after)===I.current_controller&&once(I.current_controller,I.namespace_frame.after,I.namespace_frame.before)===I.draft_controller);
ck("controller.pin",pin(I.current_controller,I.contract.roles.controller));
ck("controller.47frames_inverse",I.draft_diff.length===47&&frames(I.baseline_controller,I.draft_diff)===I.draft_controller&&frames(I.draft_controller,I.draft_diff,true)===I.baseline_controller);
const a=py(I.baseline_controller),b=py(I.current_controller),changed=Object.keys(b).filter(k=>a[k]!==b[k]);
ck("controller.five_changed_blocks",E(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate"])&&E(Object.keys(a),Object.keys(b)));
for(const k of Object.keys(b).filter(k=>!changed.includes(k)))ck("controller.literal."+k,a[k]===b[k]);
const am=met(a.NativeGate),bm=met(b.NativeGate);
for(const k of ["sources","objects","require_integrity","direct_dependencies","stage"])ck("native.literal."+k,am[k]===bm[k]);
ck("native.changed_init_execute_only",E(Object.keys(bm).filter(k=>am[k]!==bm[k]),["__init__","execute"]));
ck("reader.complete_inverse",I.reader_diff.length===2&&frames(I.baseline_reader,I.reader_diff)===I.current_reader&&frames(I.current_reader,I.reader_diff,true)===I.baseline_reader);
ck("reader.scope",has(I.current_reader,'CACHE_PREFIX = "'+I.prefix+'/origin-cache"',"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 197, 46, 16")&&I.reader_diff[1].new.length===1&&I.reader_diff[1].new[0].includes('str(relative(origin["path"])).startswith("'+I.prefix+'/")'));
ck("scope.literal",E(I.scope,I.baseline_scope));
ck("scope.inactive",I.scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>I.scope[k]===null));
ck("scope.fixed8_8_24_93_6_111",I.scope.targets.length===8&&I.scope.new_module_count===8&&I.scope.new_endpoint_count===8&&I.scope.new_native_stages===24&&I.scope.old_module_count===93&&I.scope.provider_union_count===93&&I.scope.legacy_module_count===6&&I.scope.legacy_graft_count===111);
ck("scope.branch",I.scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
ck("scope.descriptor",H(S(I.scope.targets)).sha256===I.contract.target_descriptor_sha256);
ck("scope.no_old_proofs",I.scope.old_builds===0&&I.scope.old_replays===0&&I.scope.new_tool_builds===0&&I.scope.receiver_original_requests_in_this_gate===0&&I.scope.canonical_verifier_invoked===false);
ck("contract.actual_partial",I.contract.actual_retirement_base===I.retirement.sha&&I.contract.actual_preceding_nine_result.commit===I.retirement.sha&&I.contract.future_accepted_nine_result===null);
const pr=I.contract.actual_preceding_nine_result;
ck("contract.partition3_1_5",pr.partition.accepted.length===3&&pr.partition.failed.length===1&&pr.partition.unattempted.length===5&&pr.identity.run_id===52115152059);
ck("contract.fresh_controls",E(I.contract.controls_required,["root","independent"])&&I.contract.distinct_reviewer_strings_required===true&&I.contract.current_approval===false);
ck("contract.roles24",Object.keys(I.contract.roles).length===24);
for(const [r,p]of Object.entries(I.contract.roles))ck("role.actual."+r,actual(p.path,p));
const common=["original_provider","original_import_bindings","original_graft_bindings","additional_original_imports","additional_original_restorer","union_restorer","provider_union","carrier_manifest","carrier_inventory","carrier_native_acceptances","receiving_binding","received1912","receiving_expected_plan","native1912_expected"];
for(const r of common){const x=I.contract.roles[r],y=I.baseline_contract.roles[r];ck("role.inherited."+r,E([x.bytes,x.sha256,x.git_blob],[y.bytes,y.sha256,y.git_blob]));}
ck("restorers.literal",pin(I.unchanged_restorers["restore_original_members.py"],I.contract.roles.additional_original_restorer)&&pin(I.unchanged_restorers["restore_union91.py"],I.contract.roles.union_restorer));


ck("union91.literal",I.base_union.provider_count===91&&I.base_union.providers.length===91&&E(I.union93.providers.slice(0,91),I.base_union.providers)&&E(I.union93.order.slice(0,91),I.base_union.order));
const ex=["P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile"];
ck("union93.exact",I.union93.provider_count===93&&I.union93.providers.length===93&&E(I.union93.order.slice(91),ex)&&E(I.extra_plan.providers.map(x=>x.module),ex));
ck("selection.no_accepted_nine",pr.partition.accepted.every(m=>!I.scope.targets.some(t=>t.module===m))&&I.scope.targets.every(t=>!I.union93.order.includes(t.module)));
const seen=new Set(),all=[...I.project.old_modules,...I.project.new_modules];let dag=true;
for(const t of all){const ds=t.imports.filter(m=>m.startsWith("P196."));if(!ds.every(m=>seen.has(m))||!E(ds,I.project.project_edges[t.module]))dag=false;seen.add(t.module);}
ck("project101.dag",all.length===101&&seen.size===101&&dag&&E(I.project.project_order,[...I.union93.order,...I.scope.targets.map(t=>t.module)])&&I.project.native_reexecution_of_old===0&&I.project.unselected_dependencies.length===0);
ck("project93.rows",E(I.project.old_modules,I.union93.providers.map(n=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,n[k]])))));
ck("prepare.base91_then_extra2",has(b.prepare,'restoration["provider_count"]==91','restoration["source_object_files"]==182','assert set(old)==set(EXPECTED_BASE_MODULES) and len(old)==91','extra_result=restore_existing_git2.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration)','assert canonical_json({m:old[m] for m in EXPECTED_BASE_MODULES})==base_old'));
ck("prepare.exact_old_mapping",has(b.prepare,'old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],','"object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],','"imports":entry["imports"],"restoration":row["restoration"],','"accepted_key":row["accepted_key"],"acceptance_kind":row["acceptance_kind"]}'));
ck("prepare.extra_result_and_final_context",has(b.prepare,'extra_result["status"]=="VERIFIED_EXISTING_GIT2_DATA_ONLY"','extra_result["provider_count"]==93 and extra_result["source_object_files"]==4','assert len(dependencies)==93 and set(dependencies)==set(EXPECTED_OLD_MODULES)','"source_object_files":186'));
ck("native.both_result_contexts",has(bm.__init__,'assert set(restored_result["providers"])==set(EXPECTED_BASE_MODULES)','assert set(extra_result["providers"])==set(EXPECTED_EXTRA_MODULES)','for result in (restored_result,extra_result):','assert item[role]==self.bound["dependencies"][module][role]'));
ck("native.exact24_8",has(bm.execute,'assert len(self.receipts)==24 and len(self.accepted)==8','"official_same_object_replays":8,"native_processes":24','"old_source_object_files_unchanged":186'));
ck("extra.program_pin",pin(I.extra_restorer,I.contract.roles.existing_git_restorer));
ck("extra.original_acceptance_guards",has(I.extra_restorer,'require(record == p["accepted_record"]','require(record["status"] == "STANDALONE_ACCEPTED_MODULE"','record["canonical_replay_key"] is None','dependency["toolchain"]["checker"]["sha256"] == record["checker"]["sha256"] == CHECKER_SHA','require(sha(members["dependency_context"]) == record["dependency_context_sha256"]'));
ck("extra.three_original_stages",has(I.extra_restorer,'require(len(record["stage_receipts"]) == 3','receipt["sha256"] == sha(raw)','stage["returncode"] == 0','stage["warning_seen"] is False','stage["object_hashes_before"] == stage["object_hashes_after"]','stage["direct_dependency_bindings"][dep] == base[dep]["object"]'));
ck("extra.data_only",!/\b(?:subprocess|urllib|requests|socket|os\.system)\b/.test(I.extra_restorer)&&has(I.extra_restorer,'cache.read(origin, cap)','require(pins(data) ==','"original_artifact_requests": 0, "accepted_proof_processes": 0, "native_processes": 0','"ref_mutations": 0'));
for(const p of I.extra_plan.providers)ck("extra.plan."+p.module,p.accepted_key===null&&p.production_intake_performed_by_this_preparation===false&&Object.keys(p.members).length===10&&p.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&p.accepted_record.module===p.module&&p.accepted_record.stage_receipts.length===3&&p.accepted_record.stage_receipts.every(r=>r.status==="PASS"));
ck("grafts111.count",I.grafts.grafts.length===111&&I.grafts.original_payload_downloads===0);
for(const g of I.grafts.grafts)ck("graft."+g.path,actual(g.path,g));
ck("cache197_46_16.count",I.cache.entries.length===197&&I.cache.scope.original_commits===46&&I.cache.scope.opaque_binary_entries===16&&I.cache_binding.original_address_count===197&&I.cache_binding.original_api_commit_count===46);
ck("cache.actual_subtree",leaf("origin-cache").sha===I.cache_binding.snapshot_cache_tree&&I.cache_binding.snapshot_cache_tree==="76b1baf4b026875506c41e878287587f2f87e1f3");
const addresses=new Set();
for(const e of I.cache.entries){const key=e.original_commit+":"+e.original_path;let ok=!addresses.has(key);addresses.add(key);const p=e.expected;ok=ok&&actual(e.cache_path,{bytes:p.bytes,git_blob:p.git_blob_sha1});let tree=e.original_root_tree;const parts=e.original_path.split("/");ok=ok&&parts.length===e.original_path_chain.length;for(let j=0;j<parts.length;j++){const c=e.original_path_chain[j];ok=ok&&c.parent_tree_sha===tree&&c.path===parts[j];tree=c.sha;}ok=ok&&tree===p.git_blob_sha1&&e.original_leaf.sha===p.git_blob_sha1&&e.original_leaf.size===p.bytes;ck("cache.address."+key,ok);}
ck("schemas.exact",E(I.schema_allowlist.allowed,["p196-independent-source-api-review-v1","p196-genuine-source-api-review-v1"])&&E(I.schema_allowlist.per_module,Object.fromEntries(I.scope.targets.map(t=>[t.module,t.source_review_schema]))));


function prints(body,module,eps){const ns=[...body.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),es=[...body.matchAll(/^end (.+)$/gm)].map(x=>x[1]);if(!E(ns,[module])||!E(es,[module]))return false;const start=body.indexOf("namespace "+module+"\n"),end=body.lastIndexOf("end "+module),cs=[...body.matchAll(/^#print axioms (.+)$/gm)];if(cs.length!==eps.length)return false;const resolved=[];for(const c of cs){if(eps.includes(c[1]))resolved.push(c[1]);else{if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(c[1])||!(start<c.index&&c.index<end))return false;resolved.push(module+"."+c[1]);}}return E(resolved,eps);}
const full={};
for(const t of I.scope.targets){const z=I.targets[t.module],r=JSON.parse(z.review);
for(const role of ["source","audit"]){const p={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};ck("target."+t.module+"."+role,pin(z[role],p)&&actual(t[role+"_path"],p));}
ck("target."+t.module+".review_pin",pin(z.review,t.original_source_review)&&actual(I.prefix+"/"+t.original_source_review.local_file,t.original_source_review));
ck("target."+t.module+".genuine_identity",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.schema===t.source_review_schema&&r.module===t.module&&E(r.endpoints,t.endpoints)&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false);
for(const role of ["source","audit"]){const p=r[role];ck("target."+t.module+".genuine_"+role,p.commit===t[role+"_origin_commit"]&&p.path===t[role+"_origin_path"]&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&(p.git_blob_sha1||p.git_blob)===t[role+"_git_blob"]);}
const pub={},exp={};for(const m of z.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pub[t.module+"."+m[1]]=z.source.slice(m.index+m[0].length,z.source.indexOf(":=",m.index+m[0].length)).trim();const examples=[...z.audit.matchAll(/^example\b/gm)];for(let j=0;j<examples.length;j++){const m=examples[j];exp[t.endpoints[j]]=z.audit.slice(m.index+m[0].length,z.audit.indexOf(":=",m.index+m[0].length)).trim();}
ck("target."+t.module+".full_types",E(pub,r.full_public_types)&&E(exp,r.full_expanded_types)&&E(pub,exp)&&E(Object.keys(pub),t.endpoints)&&examples.length===1);full[t.module]=pub;
ck("target."+t.module+".axiom_prints",prints(z.source,t.module,t.endpoints)&&E([...z.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
ck("target."+t.module+".imports",E([...z.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&E([...z.audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
ck("target."+t.module+".cached_original",["source","audit"].every(role=>I.cache.entries.some(e=>e.original_commit===t[role+"_origin_commit"]&&e.original_path===t[role+"_origin_path"]&&e.expected.git_blob_sha1===t[role+"_git_blob"]))&&I.cache.entries.some(e=>e.original_commit===t.original_source_review.commit&&e.original_path===t.original_source_review.path&&e.expected.git_blob_sha1===t.original_source_review.git_blob));
}
const P="P196.Example",F=P+".theoremA",cases=[
["qualified_outside","namespace "+P+"\nend "+P+"\n#print axioms "+F+"\n",true],
["bare_inside","namespace "+P+"\n#print axioms theoremA\nend "+P+"\n",true],
["bare_outside","namespace "+P+"\nend "+P+"\n#print axioms theoremA\n",false],
["wrong_qualified","namespace "+P+"\n#print axioms Other.theoremA\nend "+P+"\n",false],
["duplicate","namespace "+P+"\n#print axioms theoremA\n#print axioms "+F+"\nend "+P+"\n",false],
["wrong_bare","namespace "+P+"\n#print axioms theoremB\nend "+P+"\n",false],
["wrong_namespace","namespace Wrong\n#print axioms "+F+"\nend Wrong\n",false],
["missing","namespace "+P+"\nend "+P+"\n",false]];
for(const [n,b,w]of cases)ck("namespace.model."+n,prints(b,P,[F])===w);
ck("workflow.evidence_uploads_literal",I.baseline_workflow.slice(I.baseline_workflow.indexOf("      - uses: actions/upload-artifact@v4"))===I.current_workflow.slice(I.current_workflow.indexOf("      - uses: actions/upload-artifact@v4")));
ck("workflow.resources_permissions",has(I.current_workflow,"permissions:\n  contents: read\n  actions: read\n","timeout-minutes: 40",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',"ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200","timeout --signal=TERM --kill-after=10s 1200","cancel-in-progress: false"));
ck("workflow.token_and_fixed_actions",(I.current_workflow.match(/GITHUB_TOKEN:/g)||[]).length===1&&(I.current_workflow.match(/uses: /g)||[]).length===4&&!I.current_workflow.includes("contents: write")&&I.current_workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]"));
const failed=C.filter(x=>!x.pass);return{status:failed.length?"CONTROL_SOURCE_REVIEW_FAILED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",checks_passed:C.length-failed.length,checks_failed:failed.length,checks:C,blockers:failed.map(x=>x.id),full_public_types:full,reviewed_commit:I.current_core.sha,changed_controller_blocks:changed,operations:{python_execution:0,lean_execution:0,old_proof_replay:0,original_endpoint_requests:0,ref_mutations:0,opaque_payload_reads:0},qualification:"Independent current source/delta/control review; no inherited check counts credited as new, and no native acceptance claimed."};
}

