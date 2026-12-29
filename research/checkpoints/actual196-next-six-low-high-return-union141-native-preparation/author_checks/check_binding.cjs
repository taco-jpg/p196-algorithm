"use strict";
function run(I,H){
 const checks=[],ok=(label,value)=>checks.push({label,pass:!!value}),stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x,eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),j=n=>JSON.parse(I.files[n]);
 const b=j("binding/ACTUAL_SOURCE_BINDING.json"),e=j("binding/ACTUAL_GIT_EVIDENCE.json"),contract=j("CONTROL_REVIEW_CONTRACT.json"),actual=Object.fromEntries(e.current_prefix_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ok("actual source commit/tree",e.current_commit.sha===b.source_commit&&e.current_commit.tree.sha===b.source_tree&&e.current_commit.parents.length===1&&e.current_commit.parents[0].sha===b.rejected_source_and_correction.rejected_source);
 ok("actual prefix tree",e.current_prefix_tree.sha===b.preparation_tree&&!e.current_prefix_tree.truncated);
 ok("contract current source",contract.reviewed_commit===b.source_commit&&contract.actual_source_tree===b.source_tree&&contract.actual_preparation_tree===b.preparation_tree&&contract.source_identity_binding_pending===false&&contract.current_approval===false);
 ok("contract complete pin",eq(H(I.files["CONTROL_REVIEW_CONTRACT.json"]),b.current_control_contract_pin));
 ok("evidence complete pin",eq(H(I.files["binding/ACTUAL_GIT_EVIDENCE.json"]),b.actual_git_evidence_pin));
 ok("fixed current counts",b.scope.new_modules===6&&b.scope.new_endpoints===15&&b.scope.new_native_stages===18&&b.scope.retained_providers===141&&b.scope.prospective_project_nodes===147&&b.scope.project_edges===287);
 ok("two non-author controls",contract.controls_required.length===2&&contract.excluded_runtime_author_agent==="/root/v1_minimal_review"&&b.author_independent_approval===false);
 ok("five exact freeze fields",eq(b.allowed_scope_freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ok("future execution identity unresolved",b.future_execution_identity===null&&b.current_control_reviews===null);
 ok("all current roles equal",eq(b.roles,contract.roles)&&Object.keys(b.roles).length===102);
 for(const[role,pin]of Object.entries(b.roles)){const name=pin.path.slice(b.preparation_prefix.length+1),leaf=actual[name];ok("current actual role "+role,pin.path.startsWith(b.preparation_prefix+"/")&&leaf?.sha===pin.git_blob&&leaf?.size===pin.bytes&&leaf?.mode==="100644"&&leaf?.type==="blob"&&eq(leaf,b.actual_role_leaves[role]));}
 ok("99 input pins",Object.keys(b.input_pins).length===99);
 for(const[name,pin]of Object.entries(b.input_pins)){const leaf=actual[name];ok("current actual input "+name,leaf?.sha===pin.git_blob&&leaf?.size===pin.bytes&&leaf?.mode==="100644"&&eq(leaf,b.actual_input_leaves[name]));}
 for(const[group,count]of [["actual_control_copy_leaves",132],["actual_executable_copy_leaves",123]]){ok(group+" exact count",b[group].length===count&&new Set(b[group].map(x=>x.path)).size===count);for(const leaf of b[group]){const a=actual[leaf.path];ok(group+" "+leaf.path,a?.sha===leaf.sha&&a?.size===leaf.size&&a?.mode==="100644"&&a?.type==="blob");}}
 const cache=j("GIT_ORIGIN_CACHE_MANIFEST.json"),oldCache=j("conditional/GIT_ORIGIN_CACHE_MANIFEST.json");
 ok("literal721 prior cache",eq(cache.entries.slice(0,721),oldCache.entries));
 ok("actual740/191/63 cache",cache.entries.length===740&&Object.keys(cache.original_api_commits).length===191&&cache.entries.filter(x=>x.content_kind==="opaque_binary").length===63);
 ok("cache subtree exact DATA",e.current_prefix_tree.tree.find(x=>x.path==="origin-cache")?.sha===e.data_cache_tree&&e.data_cache_tree===b.cache.snapshot_cache_tree);
 for(const row of cache.entries){const name=row.cache_path.slice(b.preparation_prefix.length+1),leaf=actual[name];ok("current cache leaf "+row.original_commit+":"+row.original_path,leaf?.sha===row.expected.git_blob_sha1&&leaf?.size===row.expected.bytes&&leaf?.mode==="100644");}
 const grafts=j("ORIGINAL_GIT_BINDINGS.json").grafts;ok("111 physical destinations",grafts.length===111);for(const row of grafts){const leaf=actual[row.path];ok("current physical "+row.path,leaf?.sha===row.git_blob&&leaf?.size===row.bytes&&leaf?.mode==="100644");}
 const old=Object.fromEntries(e.parent_prefix_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),diff=[...new Set([...Object.keys(old),...Object.keys(actual)])].filter(k=>old[k]?.sha!==actual[k]?.sha||old[k]?.mode!==actual[k]?.mode);
 ok("exact13 current correction paths",diff.length===13&&eq([...diff].sort(),e.actual_current_delta.map(x=>x.path).sort()));
 for(const x of e.actual_current_delta)ok("actual correction delta "+x.path,eq(old[x.path]||null,x.before)&&eq(actual[x.path]||null,x.after));
 for(let i=0;i<e.current_prefix_chain.length;i++){const a=e.current_ancestor_trees[i],o=e.parent_ancestor_trees[i],component=e.current_prefix_chain[i].path;ok("unchanged outside prefix level "+i,a.sha===e.current_prefix_chain[i].tree&&o.sha===e.parent_prefix_chain[i].tree&&eq(a.tree.filter(x=>x.path!==component),o.tree.filter(x=>x.path!==component)));}
 const u=j("PROVIDER_UNION141.json"),base=j("PROVIDER_UNION139.json"),plan=j("EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json"),ad=j("custody/ROOT_ADMISSION.json"),d=j("custody/VERIFIED_ORIGINALS.json");
 ok("literal139 complete provider rows",eq(u.providers.slice(0,139),base.providers));
 ok("full141 admitted union",u.providers.length===141&&u.ready_provider_count===141&&u.ready_source_object_files===282&&u.historical_root_custody_admission_confirmed===true);
 ok("Root final admission exact",ad.status==="PASS"&&ad.checks_failed===0&&ad.selected_available_provider_count===141&&eq(H(I.files["custody/ROOT_ADMISSION.json"]),{bytes:b.root_custody_admission.bytes,sha256:b.root_custody_admission.sha256,git_blob:b.root_custody_admission.git_blob}));
 ok("accepted pair descriptor/carrier exact",eq(plan.groups[0].descriptor_origin,b.accepted_pair_descriptor)&&eq(plan.groups[0].carrier,d.carrier)&&d.carrier.commit===b.accepted_pair_carrier.commit);
 for(const r of u.providers.slice(139))ok("current received import-only "+r.module,r.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&r.source.received_commit===d.carrier.commit&&r.object.commit===d.carrier.commit&&r.trace===null&&r.accepted_key===null&&r.accepted_proof_replay_allowed===false&&!b.targets.some(t=>t.module===r.module));
 ok("139 historical context/6receipts/17members",d.historical_context_provider_count===139&&d.original_stage_receipts===6&&d.selected_member_count===17);
 ok("exact278 then282 source/object boundary",b.restoration_boundaries.literal_base_source_object_files===278&&b.restoration_boundaries.received_source_object_files===4&&b.restoration_boundaries.total_source_object_files===282);
 ok("strict5290 stage",b.strict_native_stage.bytes===5290&&b.strict_native_stage.git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 const allow=j("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),helper=I.files["source_review_contract.py"];
 ok("repaired schema actual interface",allow.schema==="p196-next-six-source-review-schema-allowlist-v1"&&helper.includes('schemas["schema"] == "p196-next-six-source-review-schema-allowlist-v1"')&&H(helper).git_blob===b.input_pins["source_review_contract.py"].git_blob);
 ok("all prepared operation counters zero",Object.values(b.operations).every(v=>v===0));
 return{schema:"p196-six-actual-source-binding-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Current immutable identity, complete role/copy/cache/physical metadata checks only. No prepared runtime or parser was invoked."};
}
module.exports={run};
