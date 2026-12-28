function blocks(S,indent=""){const re=new RegExp("^"+indent+"(?:def|class) ([A-Za-z0-9_]+)","gm");const matches=[...S.matchAll(re)],out={};for(let i=0;i<matches.length;i++)out[matches[i][1]]=S.slice(matches[i].index,i+1<matches.length?matches[i+1].index:S.length);return out;}
export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:!!ok}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const P=I.prefix,core=I.core.sha,contract=JSON.parse(T["CONTROL_REVIEW_CONTRACT.json"]),scope=JSON.parse(T["scope.json"]),source=T["prepare_next_history_gate.py"];
 const leaf=new Map(I.leaves.map(x=>[x.path,x])),boundLeaf=new Map(leaf);
 for(const d of I.binding_delta){const rel=d.path.slice(P.length+1);if(d.after)boundLeaf.set(rel,d.after);else boundLeaf.delete(rel);}
 c("actual-core-sole-data-parent",I.core.parents.length===1&&I.core.parents[0].sha===I.data.sha&&I.core.tree.sha===I.expected_core_tree);
 c("actual-data-sole-retirement-parent",I.data.parents.length===1&&I.data.parents[0].sha===I.retirement&&I.data.tree.sha===I.expected_data_tree);
 c("actual-binding-sole-core-parent",I.bound.parents.length===1&&I.bound.parents[0].sha===core);
 c("exact-five-documentary-binding-changes",I.binding_delta.length===5&&I.binding_delta.every(x=>[P+"/CONTROL_REVIEW_CONTRACT.json",P+"/READINESS.json"].includes(x.path)||(!x.before&&x.path.startsWith(P+"/binding/"))));
 c("current-contract-bound-to-core",contract.reviewed_commit===core&&contract.source_identity_binding_pending===false);
 c("scope-inactive",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 c("fixed-six-nine-eighteen-118",scope.targets.length===6&&scope.new_module_count===6&&scope.new_endpoint_count===9&&scope.new_native_stages===18&&scope.old_module_count===118&&scope.provider_union_count===118&&scope.portable_provider_ready_count===118);
 c("legacy-grafts-remain111",scope.legacy_module_count===6&&scope.legacy_graft_count===111);
 c("no-accepted-native-build-replay",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.receiver_original_requests_in_this_gate===0);
 c("exact-target-descriptor",H(JSON.stringify(norm(scope.targets))).sha256===contract.target_descriptor_sha256);
 c("six-current-source-author-checks-returned",I.source_checks.passed===209&&I.source_checks.failed===0&&I.source_checks.complete_source_audit_review_bodies===18);
 c("width-eleven-absent-from-native-targets",scope.targets.every(x=>!x.module.endsWith(".Actual196WidthElevenProfile")));
 for(const [role,r] of Object.entries(contract.roles)){const rel=r.path.slice(P.length+1),b=leaf.get(rel);c("role:"+role,eq(H(T[rel]),pin(r))&&b?.sha===r.git_blob&&b?.size===r.bytes&&b?.mode==="100644");}
 const inPins=I.input_pins;
 c("all-53-input-pins-present",Object.keys(inPins).length===53&&Object.values(inPins).every(x=>x&&Object.keys(x).sort().join(",")==="bytes,git_blob,sha256"));
 for(const [rel,r] of Object.entries(inPins)){const b=leaf.get(rel);c("input:"+rel,eq(H(T[rel]),pin(r))&&b?.sha===r.git_blob&&b?.size===r.bytes);}
 c("fixed74-controls65-executable-files",I.control_files.length===74&&I.exec_files.length===65);
 for(const rel of I.control_files){const b=boundLeaf.get(rel),p=H(T[rel]);c("control:"+rel,b?.sha===p.git_blob&&b?.size===p.bytes);}
 for(const rel of I.exec_files){const b=leaf.get(rel),p=H(T[rel]);c("executable:"+rel,b?.sha===p.git_blob&&b?.size===p.bytes);}
 const delta=JSON.parse(T["CONTROL_DELTA.json"]),components=[
 ["controller","prepare_next_history_gate.py",delta.controller.frames],
 ["workflow","research-serotine95-next-history.yml.txt",delta.workflow.frames],
 ["origin_cache_adapter","git_origin_cache.py",delta.origin_cache_adapter.frames],
 ["source_review_contract","source_review_contract.py",delta.source_review_contract.frames],
 ["width_eleven_restorer","restore_received_width_eleven.py",delta.width_eleven_restorer.delta.frames]];
 const inverses={};
 for(const [role,file,frames] of components){let z=T[file],ok=true;for(let k=frames.length-1;k>=0;k--){const f=frames[k],n=z.split(f.after).length-1;if(n!==(f.count??1)){ok=false;break;}z=z.split(f.after).join(f.before);}inverses[role]=z;c(role+":complete-reverse-frame-baseline",ok&&eq(H(z),delta[role].before));let fwd=z;for(const f of frames)fwd=fwd.split(f.before).join(f.after);c(role+":exact-forward-body",fwd===T[file]);}
 c("whole-held-f443-controller-literal",inverses.controller===T["@baseline_controller"]);
 const F=JSON.parse(T["FUNCTION_BINDINGS.json"]),B=blocks(source),oldB=blocks(T["@baseline_controller"]);
 c("exact23-unchanged-controller-blocks",F.controller.filter(x=>x.literal).length===23);
 for(const f of F.controller)c("controller-block:"+f.name,eq(H(B[f.name]),f.after)&&eq(H(oldB[f.name]),f.before)&&(!f.literal||B[f.name]===oldB[f.name]));
 const N=blocks(B.NativeGate,"    "),O=blocks(oldB.NativeGate,"    ");
 c("exact-five-unchanged-native-methods",F.native_methods.filter(x=>x.literal).length===5);
 for(const f of F.native_methods)c("native-method:"+f.name,eq(H(N[f.name]),f.after)&&eq(H(O[f.name]),f.before)&&(!f.literal||N[f.name]===O[f.name]));
 c("strict-stage5290-literal",H(N.stage).bytes===5290&&N.stage===O.stage&&H(N.stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 c("single-thread-strict-flags",source.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 c("resource-budget-preserved",B.native_limits===oldB.native_limits&&B.child_limits===oldB.child_limits&&source.includes("BUDGET=1200"));
 c("ready-gate-inputs",source.includes("RECOVERY_INPUTS_READY=True")||source.includes("RECOVERY_INPUTS_READY = True"));

 const union=JSON.parse(T["PROVIDER_UNION118.json"]),oldUnion=JSON.parse(T["PROVIDER_UNION117.json"]),case11=JSON.parse(T["received-width-eleven-groups/run-52189351223/CASE.json"]),desc=JSON.parse(T["@received_descriptor"]),plan=JSON.parse(T["EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json"]),last=union.providers.at(-1);
 c("literal117-provider-prefix",union.provider_count===118&&union.source_object_files===236&&eq(union.providers.slice(0,117),oldUnion.providers)&&oldUnion.providers.length===117);
 c("single-W11-appended",union.providers.length===118&&last.module==="P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile"&&eq(union.order,union.providers.map(x=>x.module)));
 c("W11-no-new-acceptance-key",last.accepted_key===null&&last.trace===null&&last.accepted_proof_replay_allowed===false&&last.restoration==="received_width_eleven");
 c("W11-original-accepted-record-literal",eq(last.acceptance.record,case11.providers[0].accepted_record)&&eq(last.acceptance.record,desc.accepted_records[0]));
 c("W11-historical117-context-literal",eq(case11.expected_old_objects,desc.expected_old_objects)&&case11.original_old_module_count===117&&desc.historical_context_provider_count===117);
 c("W11-four-full-type-maps-literal",eq(desc.full_public_types[last.module],case11.providers[0].full_type));
 c("W11-carrier-and-original-partition-literal",eq(plan.groups[0].carrier,desc.carrier)&&eq(plan.groups[0].original,case11.original)&&eq(plan.groups[0].original_partition,case11.original_partition));
 c("W11-actual-descriptor-identity",plan.groups[0].descriptor_origin.commit==="a83b478cc913d52c5707b843df091b657a5291ac"&&eq(pin(plan.groups[0].descriptor_origin),H(T["@received_descriptor"])));
 c("W11-whole-source-object-identity",last.source.sha256===case11.providers[0].source.sha256&&last.object.sha256===case11.providers[0].object.sha256&&last.object.git_blob==="489ec502bad5a8adc564abe9b63b906fc64d7223"&&last.object.bytes===312672);
 c("W11-direct-dependency-and-member-identity",eq(last.imports,case11.providers[0].imports)&&Object.entries(last.member_origins).every(([role,o])=>eq(o,desc.carrier.members[last.module+"/"+role])));
 c("plan117-plus1-counts",plan.provider_count_before===117&&plan.provider_count_after===118&&plan.source_object_files_after===236&&plan.groups.length===1&&plan.groups[0].selected_member_count===10);
 c("plan-data-only-operations",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(x=>plan[x]===0));
 c("exact-received-validator-body",T["validate_received_originals.py"]===T["@held_validator"]);
 c("restorer-has-no-process-or-network-import",!/^(?:from|import) (?:subprocess|requests|urllib|socket|os)\b/m.test(T["restore_received_width_eleven.py"]));
 c("old117-snapshot-preservation-enforced",source.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION117_MODULES})==old117_snapshot'));
 c("newW11-gate-context-integrity-enforced",source.includes('received_width_eleven_result_sha256')&&source.includes('existing3_result,native8_result,w11_result'));
 const manifest=JSON.parse(T["GIT_ORIGIN_CACHE_MANIFEST.json"]),baseline=JSON.parse(T["@baseline_manifest"]),key=r=>r.original_commit+":"+r.original_path,by=new Map(manifest.entries.map(x=>[key(x),x])),oldBy=new Map(baseline.entries.map(x=>[key(x),x])),strip=r=>Object.fromEntries(Object.entries(r).filter(([k])=>k!=="cache_path"));
 c("actual401-75-40-cache-counts",manifest.entries.length===401&&by.size===401&&Object.keys(manifest.original_api_commits).length===75&&manifest.entries.filter(x=>x.content_kind==="opaque_binary").length===40);
 c("all388-original-mappings-retained",baseline.entries.length===388&&baseline.entries.every(x=>eq(strip(x),strip(by.get(key(x))||{}))));
 c("all71-original-commit-records-literal",Object.keys(baseline.original_api_commits).length===71&&Object.entries(baseline.original_api_commits).every(([k,v])=>eq(v,manifest.original_api_commits[k])));
 c("exact13-new-addresses",manifest.entries.filter(x=>!oldBy.has(key(x))).length===13);
 c("all401-cache-leaves-actual",manifest.entries.every(x=>{const b=leaf.get(x.cache_path.slice(P.length+1));return b?.sha===x.expected.git_blob_sha1&&b?.size===x.expected.bytes&&b?.mode==="100644";}));
 c("all-cache-paths-current-prefix",manifest.entries.every(x=>x.cache_path===P+"/origin-cache/"+x.original_commit+"/"+x.original_path));
 c("all-original-leaf-pins-retained",manifest.entries.every(x=>x.original_leaf.sha===x.expected.git_blob_sha1&&x.original_leaf.size===x.expected.bytes&&eq(x.original_path_chain.at(-1).sha,x.expected.git_blob_sha1)));
 c("new-W11-member-actual-origins",Object.entries(desc.carrier.members).every(([role,o])=>{const r=by.get(o.commit+":"+o.path);return r&&r.expected.git_blob_sha1===o.git_blob&&r.expected.sha256===o.sha256&&r.expected.bytes===o.bytes;}));
 const cacheBinding=JSON.parse(T["ORIGIN_CACHE_BINDING.json"]);
 c("cache-actual-DATA-bound",cacheBinding.snapshot_commit===I.data.sha&&cacheBinding.snapshot_tree===I.data.tree.sha&&eq(cacheBinding.snapshot_actual_metadata,I.data)&&cacheBinding.address_count===401&&cacheBinding.original_api_commit_count===75&&cacheBinding.opaque_member_count===40);
 c("cache-manifest-full-pin",eq(H(T["GIT_ORIGIN_CACHE_MANIFEST.json"]),pin(cacheBinding.manifest_origin)));
 c("no-original-or-opaque-body-requests",I.original_requests===0&&I.opaque_body_reads===0&&I.accepted_proof_processes===0);
 return {schema:"p196-root95-native118-independent-control-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
