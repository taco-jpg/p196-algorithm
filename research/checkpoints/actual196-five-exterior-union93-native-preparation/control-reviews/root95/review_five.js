function reviewFive(I,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const F=I.current,B=I.baseline,P=n=>JSON.parse(F[n]),Q=n=>JSON.parse(B[n]);
 const delta=P("CONTROL_DELTA.json"),contract=P("CONTROL_REVIEW_CONTRACT.json"),scope=P("scope.json"),targets=P("TARGETS.json"),project=P("PROJECT_CLOSURE.json"),oldScope=Q("scope.json");
 C("exact_current_core",I.core.sha==="c8d4d76d4e8f443e177cb9f7a5ce12fa06d07d61"&&I.core.tree.sha==="80376e29af1fac7f554fc5f113e8a05c9fefaafc"&&I.core.parents.length===1&&I.core.parents[0].sha==="1c9ae13d38434de8392f238ac8e7f1f2f8008dc3");
 C("unarmed_current_scope",scope.status==="PREPARED_INACTIVE"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("fixed_5_5_15_93_6_111",scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===93&&scope.provider_union_count===93&&scope.legacy_module_count===6&&scope.legacy_graft_count===111);
 C("no_old_reexecution_or_canonical_mutation",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 C("current_targets_are_literal_scope_targets",eq(scope.targets,targets));
 C("only_original_targets_4_through_8",eq(targets.map(t=>t.module),oldScope.targets.slice(3).map(t=>t.module)));
 C("all_24_complete_control_role_pins",Object.keys(contract.roles).length===24&&Object.values(contract.roles).every(p=>{const s=F[p.path.slice(I.prefix.length+1)],h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;}));
 const controller=F["prepare_five_union93_gate.py"],oldController=B["prepare_eight_union93_gate.py"],workflow=F["research-serotine95-five-exterior-union93.yml.txt"],oldWorkflow=B["research-serotine95-eight-exterior-union93.yml.txt"];
 C("actual_baseline_controller_pin",eq(H(oldController),delta.controller_before)&&H(oldController).git_blob==="0d40293e33a7fdd76ffd3a563c64590090d1c609");
 C("actual_current_controller_pin",eq(H(controller),delta.controller_after));
 C("actual_workflow_pins",eq(H(workflow),delta.workflow_after)&&eq(H(oldWorkflow),delta.workflow_before));
 function apply(text,frames,reverse){for(const f of reverse?[...frames].reverse():frames){const from=reverse?f.after:f.before,to=reverse?f.before:f.after;if(!from||text.split(from).length!==2)throw Error("Frame multiplicity "+f.id);text=text.replace(from,to);}return text;}
 const cf=delta.frames.filter(f=>f.file==="prepare_five_union93_gate.py"),wf=delta.frames.filter(f=>f.file==="research-serotine95-five-exterior-union93.yml.txt");
 C("complete_controller_forward_and_inverse",apply(oldController,cf,false)===controller&&apply(controller,cf,true)===oldController);
 C("complete_workflow_forward_and_inverse",apply(oldWorkflow,wf,false)===workflow&&apply(workflow,wf,true)===oldWorkflow);
 C("complete_reader_forward_and_inverse",apply(B["git_origin_cache.py"],delta.reader_frames,false)===F["git_origin_cache.py"]&&apply(F["git_origin_cache.py"],delta.reader_frames,true)===B["git_origin_cache.py"]);
 function blocks(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+).*$/gm)];return Object.fromEntries(ms.map((m,j)=>[m[1],s.slice(m.index,ms[j+1]?.index??s.length)]));}
 const ob=blocks(oldController),nb=blocks(controller);
 const changed=Object.keys(ob).filter(n=>ob[n]!==nb[n]);
 C("only_four_changed_callables",eq(changed,["load_scope","bind_control_review","preflight","NativeGate"])&&eq(Object.keys(ob),Object.keys(nb)));
 C("whole_prepare_restoration_and_resources_literal",["prepare","restore_original_imports","native_limits","child_limits","observed_axioms","execute","collect","main"].every(n=>ob[n]===nb[n]));
 C("strict_native_stage_body_literal",ob.NativeGate.slice(0,ob.NativeGate.indexOf("assert len(self.receipts)"))===nb.NativeGate.slice(0,nb.NativeGate.indexOf("assert len(self.receipts)")));
 const countEdits={"callable:load_scope":4,"callable:bind_control_review":5,"callable:preflight":7,"callable:NativeGate":3};
 C("nineteen_explicit_controller_line_changes",Object.entries(countEdits).every(([id,n])=>{const f=delta.frames.find(x=>x.id===id),a=f.before.split("\n"),b=f.after.split("\n");return a.length===b.length&&a.filter((x,i)=>x!==b[i]).length===n;}));
 const restore=P("RESTORATION_DELTA.json");
 C("unchanged_91_plus_2_program_and_plan_pins",Object.entries({...restore.unchanged_programs,...restore.unchanged_plans}).every(([n,p])=>eq(H(F[n]),p))&&restore.complete_provider_count===93&&restore.complete_source_object_files===186);
 C("provider93_literal_baseline",F["PROVIDER_UNION93.json"]===B["PROVIDER_UNION93.json"]);
 const union=P("PROVIDER_UNION93.json"),base=P("PROVIDER_UNION.json"),extra=P("EXTRA_PROVIDER_RESTORATION_PLAN.json");
 C("base91_exact_prefix",base.provider_count===91&&union.provider_count===93&&eq(union.providers.slice(0,91),base.providers));
 C("two_existing_original_providers",extra.providers.length===2&&extra.provider_count_before===91&&extra.provider_count_after===93&&eq(extra.providers.map(x=>x.module),union.order.slice(91)));
 C("all_project_old_nodes_preserved",eq(project.old_modules,Q("PROJECT_CLOSURE.json").old_modules)&&project.old_modules.length===93);
 C("fixed_new_DAG_nodes_and_edges",eq(project.project_order,union.order.concat(targets.map(t=>t.module)))&&project.project_order.length===98&&eq(project.new_modules,targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 const seen=new Set;let dag=true;for(const node of project.old_modules.concat(project.new_modules)){const deps=node.imports.filter(n=>n.startsWith("P196."));if(!eq(project.project_edges[node.module],deps)||deps.some(n=>!seen.has(n))||seen.has(node.module))dag=false;seen.add(node.module);}
 C("topological_closure_without_missing_suppliers",dag&&seen.size===98&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 const excluded=oldScope.targets.slice(0,3).map(t=>t.module);
 C("accepted_EIGHT3_excluded_from_targets_and_providers",excluded.every(n=>!project.project_order.includes(n)&&!targets.some(t=>t.imports.includes(n))));
 const cache=P("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=Q("GIT_ORIGIN_CACHE_MANIFEST.json"),binding=P("ORIGIN_CACHE_BINDING.json");
 const key=e=>e.original_commit+":"+e.original_path,now=new Map(cache.entries.map(e=>[key(e),e]));
 C("cache200_addresses48_origins16_opaque",cache.entries.length===200&&Object.keys(cache.original_api_commits).length===48&&cache.entries.filter(e=>e.content_kind==="opaque_binary").length===16);
 C("all197_historical_mappings_literal_except_transport_prefix",oldCache.entries.length===197&&oldCache.entries.every(e=>{const n=now.get(key(e));return n&&eq({...e,cache_path:""},{...n,cache_path:""});}));
 C("all46_original_API_metadata_records_literal",Object.keys(oldCache.original_api_commits).length===46&&Object.entries(oldCache.original_api_commits).every(([k,v])=>eq(cache.original_api_commits[k],v)));
 const additions=cache.entries.filter(e=>!oldCache.entries.some(o=>key(o)===key(e))),sd=P("SOURCE_SCOPE_DELTA.json");
 C("only_three_repaired_source_audit_review_addresses_added",additions.length===3&&sd.added_cache_addresses.every(a=>additions.some(e=>e.original_commit===a.commit&&e.original_path===a.path&&e.expected.bytes===a.pin.bytes&&e.expected.sha256===a.pin.sha256&&e.expected.git_blob_sha1===a.pin.git_blob)));
 C("actual_cache_root_and_untruncated_tree",I.cache_path.root_tree===I.core.tree.sha&&I.cache_path.leaf.sha===binding.snapshot_cache_tree&&I.cache_tree.sha===binding.snapshot_cache_tree&&!I.cache_tree.truncated);
 const actualLeaves=new Map(I.cache_tree.tree.filter(x=>x.type==="blob").map(e=>[e.path,e]));
 C("all200_actual_cache_leaf_metadata",actualLeaves.size===200&&cache.entries.every(e=>{const p=e.cache_path.slice((I.prefix+"/origin-cache/").length),a=actualLeaves.get(p);return a&&a.sha===e.expected.git_blob_sha1&&a.size===e.expected.bytes&&a.type===e.expected.type&&a.mode===e.expected.mode;}));
 C("literal_all_original_address_root_path_leaf_bindings",cache.entries.every(e=>{const m=cache.original_api_commits[e.original_commit],chain=e.original_path_chain;if(!m||m.sha!==e.original_commit||m.tree.sha!==e.original_root_tree||!chain.length||chain[0].parent_tree_sha!==e.original_root_tree)return false;for(let j=1;j<chain.length;j++)if(chain[j].parent_tree_sha!==chain[j-1].sha)return false;const leaf=chain.at(-1);return chain.map(x=>x.path).join("/")===e.original_path&&leaf.sha===e.original_leaf.sha&&leaf.size===e.expected.bytes&&leaf.sha===e.expected.git_blob_sha1;}));
 C("historical_reader_counts_only_changed",delta.reader_frames.length===2&&F["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 200, 48, 16"));
 const ap=controller.indexOf("INPUT_PINS=")+11,ep=controller.indexOf("\n}",ap)+2,inputPins=JSON.parse(controller.slice(ap,ep));
 C("all22_current_runtime_input_pins",Object.keys(inputPins).length===22&&Object.entries(inputPins).every(([n,p])=>{const h=H(F[n]);return h.bytes===p.bytes&&h.sha256===p.sha256;}));
 const inventory=P("FULL_TYPE_INVENTORY.json"),types=P("FULL_PUBLIC_TYPES.json"),schemas=P("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 C("full5_current_type_inventory",inventory.full_endpoint_count===5&&inventory.modules.length===5&&eq(inventory.modules.map(x=>x.module),targets.map(t=>t.module)));
 function imports(s){return s.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7));}
 function declarations(s,module){return Object.fromEntries([...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>[module+"."+m[1],s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)).trim()]));}
 function examples(s,endpoints){return Object.fromEntries([...s.matchAll(/^example\b/gm)].map((m,i)=>[endpoints[i],s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)).trim()]));}
 for(let i=0;i<targets.length;i++){
  const t=targets[i],n=t.module.split(".").at(-1),source=F[t.source_path.slice(I.prefix.length+1)],audit=F[t.audit_path.slice(I.prefix.length+1)],review=P(t.original_source_review.local_file),sh=H(source),ah=H(audit),rh=H(F[t.original_source_review.local_file]),inv=inventory.modules[i];
  C("target"+i+"_complete_source_audit_and_review_pins",sh.bytes===t.source_bytes&&sh.sha256===t.source_sha256&&sh.git_blob===t.source_git_blob&&ah.bytes===t.audit_bytes&&ah.sha256===t.audit_sha256&&ah.git_blob===t.audit_git_blob&&rh.bytes===t.original_source_review.bytes&&rh.sha256===t.original_source_review.sha256&&rh.git_blob===t.original_source_review.git_blob);
  C("target"+i+"_original_source_API_authority",review.schema===t.source_review_schema&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&eq(review.endpoints,t.endpoints)&&review.native_acceptance===false&&review.checks_failed===0&&review.checks_passed>0&&eq(review.blockers,[]));
  C("target"+i+"_all_imported_types_literal",eq(declarations(source,t.module),review.full_public_types)&&eq(examples(audit,t.endpoints),review.full_expanded_types)&&eq(review.full_public_types,review.full_expanded_types)&&eq(inv.full_public_types,review.full_public_types)&&eq(inv.explicit_argument_counts,review.explicit_argument_counts));
  C("target"+i+"_imports_and_endpoint_identity",eq(imports(source),t.imports)&&eq(imports(audit),[t.module])&&t.endpoints.length===1&&eq(inv.endpoints,t.endpoints)&&eq(inv.imports,t.imports));
  const originSlots=["source","audit"].every(role=>{const p=review[role];return p.commit===t[role+"_origin_commit"]&&p.path===t[role+"_origin_path"]&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob_sha1===t[role+"_git_blob"];});
  C("target"+i+"_same_saved_original_sources",originSlots&&schemas.per_module[t.module]===t.source_review_schema&&schemas.allowed.includes(t.source_review_schema));
  const old=oldScope.targets[i+3];
  C("target"+i+"_unchanged_audit_and_other_sources",t.audit_sha256===old.audit_sha256&&t.audit_bytes===old.audit_bytes&&(i===0||(t.source_sha256===old.source_sha256&&t.source_bytes===old.source_bytes)));
 }
 const repaired=F[targets[0].source_path.slice(I.prefix.length+1)];
 C("exact_two_byte_measured1439_repair",repaired.replace("simp only [hl0,hl1,hl2,a]","simp only [hl0,hl1,hl2]")===B.measured1439Source&&H(repaired).bytes-H(B.measured1439Source).bytes===2&&targets[0].source_origin_commit==="8cdb3b2e7c83a1af4ce06647e95ac1a825d817bd"&&targets[0].original_source_review.commit==="63b906390ec575ff72c1b0bc6c6b76513a2765b3");
 const result=P("PRECEDING_EIGHT_PARTIAL_ACCEPTANCES.json");
 C("actual_prior3_1_4_partition_matches_selected_continuation",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.checks_failed===0&&result.partition.accepted.length===3&&result.partition.failed.length===1&&result.partition.unattempted.length===4&&eq(targets.map(t=>t.module),result.partition.failed.concat(result.partition.unattempted)));
 C("all_current_controls_pending",contract.current_root_control===null&&contract.current_independent_control===null&&contract.current_approval===false);
 C("workflow_exact_branch_attempt_owner_and_resources",workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 1200")&&workflow.includes("taskset -c")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200")&&workflow.includes("retention-days: 90"));
 C("strict_scope_control_and_source_binding_guards",nb.preflight.includes('assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&nb.preflight.includes('assert len(reviewers)==len(set(reviewers))==2')&&nb.preflight.includes('assert public==expanded')&&nb.bind_control_review.includes('assert review["reviewed_commit"]==scope["source_commit"]'));
 return{schema:"p196-root95-five-static-review-result-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,source_commit:I.core.sha,changed_callables:changed,full_source_audit_review_pairs:5,current_control_roles:24,baseline_proof_reexecutions:0,original_endpoint_requests:0,native_processes:0,python_execution_claimed:false};
}
