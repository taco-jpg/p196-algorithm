"use strict";
const rows=[];
const T=Object.fromEntries(I.texts.map(x=>[x.role,x]));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sameId=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
function check(id,ok,detail){rows.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
function has(role,id,needle){check(id,T[role].body.includes(needle),{source:T[role].identity.git_blob,needle});}
function fn(role,name){return I.contracts.contracts.find(c=>c.role===role&&c.name===name).body;}
for(const t of I.texts) {
 check("identity."+t.role,sameId(H.ident(t.body),t.identity)&&t.identity.git_blob===t.expected_git_blob);
}
for(const c of I.contracts.contracts) {
 const source=T[c.role];
 check("contract.source."+c.name,sameId(c.source,source.identity));
 const exact=source.body.split("\n").slice(c.first_line-1,c.last_line).join("\n")+"\n";
 check("contract.literal."+c.name,c.body===exact&&sameId(H.ident(exact),c.identity));
}
const spec=JSON.parse(T.semantic_carrier.body);
for(const m of spec.members) check("spec.member."+m.path,sameId(H.ident(m.body),m.identity));
const spans=JSON.parse(spec.members.find(m=>m.path==="RK494_SPEC_SOURCE_SPANS.json").body);
check("spec.six.exact_count",spans.excerpts.length===6);
for(const e of spans.excerpts){
 const s=I.texts.find(t=>t.identity.git_blob===e.source.git_blob);
 check("spec.span.source."+e.role,!!s&&sameId(s.identity,e.source));
 const b=s.body.split("\n").slice(e.first_line-1,e.last_line).join("\n")+"\n";
 check("spec.span.literal."+e.role,e.body===b&&sameId(H.ident(b),e.excerpt_identity));
}
const assertions=[
["canonical_verify","recipe.current_path",'base = os.path.join(LEAN, ".lake", "build", "lib", "lean", *m.split("."))'],
["canonical_verify","recipe.toolchain",'TOOLCHAIN = open(os.path.join(LEAN, "lean-toolchain")).read().strip()'],
["canonical_verify","recipe.hash_init",'h = hashlib.sha256(TOOLCHAIN.encode())'],
["canonical_verify","recipe.object_bytes",'with open(base + ".olean", "rb") as f:'],
["canonical_verify","recipe.optional_current_trace",'if os.path.exists(base + ".trace"):\n            h.update(open(base + ".trace", "rb").read())'],
["canonical_verify","recipe.missing_read_is_not_key",'except OSError:\n        return None'],
["canonical_verify","recipe.ledger_equality",'todo_mods = [m for m in check_mods if keys[m] is None or ledger.get(m) != keys[m]]'],
["canonical_verify","recipe.actual_unchanged_count",'"accepted_unchanged_count": len(check_mods) - len(todo_mods)'],
["canonical_verify","recipe.actual_requested_count",'"requested_replay_count": len(todo_mods)'],
["canonical_verify","recipe.accepted_keys_require_saved_ledger",'"accepted_module_keys": {m: keys[m] for m in check_mods if keys[m] and ledger.get(m) == keys[m]}'],
["canonical_verify","recipe.success_precedes_write",'if rc != 0: bad_chunks.append(mods)\n                else:\n                    for m in mods:\n                        if keys[m]: ledger[m] = keys[m]'],
["canonical_verify","rules.actual_current_head",'["git", "-C", ROOT, "rev-parse", "HEAD"]'],
["canonical_verify","rules.no_native_after_rules_only",'if RULES_ONLY:\n    REPORT["status"] = "passed"'],
["canonical_verify","rules.other_phases_not_run",'REPORT["phases"][phase] = {"status": "not-run", "reason": "rules-only mode"}'],
["validator","phase.exact_pass",'report["status"] == "passed" and not report.get("errors")'],
["validator","phase.exact_four",'set(phases) == {"rules", "build", "kernel_replay", "axioms"}'],
["validator","phase.build_return",'phases["build"]["returncode"] == 0'],
["validator","phase.build_count",'len(selected) == len(set(selected)) == phases["build"]["selected_module_count"]'],
["validator","phase.key_domain",'set(keys) == set(selected) and len(keys) == replay["module_count"]'],
["validator","phase.zero_incomplete",'replay["incomplete_count"] == 0'],
["validator","phase.count_partition",'replay["accepted_unchanged_count"] + replay["requested_replay_count"] == len(keys)'],
["validator","phase.key_shape",'re.fullmatch(r"[0-9a-f]{64}", value) for value in keys.values()'],
["validator","phase.audit_domain",'len(requested) == len(set(requested)) and set(requested) == set(audits)'],
["validator","phase.audit_count",'sum(len(a["requested"]) for a in audits.values()) == phases["axioms"]["endpoint_entries_checked"]'],
["validator","phase.observed_endpoint_domain",'set(audit["requested"]) == set(audit["observed_axioms"])'],
["validator","phase.axiom_policy",'all(set(axioms) <= allowed for axioms in audit["observed_axioms"].values())'],
["validator","phase.source_fingerprint",'source_fingerprint(report) == report["source_tree_sha256"]'],
["validator","baseline.three_records",'len(members) == len(names) and {m.name for m in members} == names'],
["validator","baseline.full_mode",'receipt["ci"]["mode"] == "full" and report["mode"] == "full"'],
["validator","baseline.report_hash",'receipt["report"]["sha256"] == sha256(raw["active_ci_report.json"])'],
["validator","baseline.manifest_same_inputs",'manifest["working_copy_matches_verified_inputs"] and not manifest["mismatched_paths"]'],
["validator","composition.ordered_distinct",'len({p.resolve() for p in paths}) == len(paths)'],
["validator","composition.changed_mode",'report["mode"] == "changed"'],
["validator","composition.first_baseline",'reports[0][2]["base"] == manifest["baseline_commit"]'],
["validator","composition.baseline_sources_immutable",'all(snap["source_modules_sha256"].get(name) == digest for name, digest in old_sources.items())'],
["validator","composition.global_inputs_immutable",'global_inputs == old_global_inputs and all(inputs[p] == old_inputs[p] for p in global_inputs)'],
["validator","composition.verifier_identity",'old["verification_script_sha256"] == sha256((root / "tools/verify.py").read_bytes())'],
["validator","composition.support_identity",'Path(name).name == name and sha256((root / "tools" / name).read_bytes()) == digest'],
["validator","composition.compiler_identity",'current["compiler_version"] == old["compiler_version"]'],
["validator","composition.additive_sources",'set(prior_sources) <= set(sources)'],
["validator","composition.new_cohort_covered",'new_cohort <= selected <= set(sources)'],
["validator","composition.changed_contracts_covered",'required_audits <= set(audits)'],
["validator","composition.exact_audit_order",'audit["requested"] == projects[name]["endpoints"]'],
["validator","composition.registry_scope_counts",'current["registered_projects"] == len(next_projects)'],
["validator","composition.accepted_union",'accepted_modules.update(current["phases"]["kernel_replay"]["accepted_module_keys"])'],
["validator","composition.final_all_sources",'current["source_modules_sha256"] == snap["source_modules_sha256"]'],
["validator","composition.final_all_contracts",'known_projects == set(projects) and changed_projects <= audited_projects'],
["validator","composition.final_all_modules",'accepted_modules == set(snap["source_modules_sha256"])'],
["validator","composition.no_current_full_run",'"Current active source coverage is composed from a full baseline and ordered exact additive changed-source gates; no single current full run is asserted."'],
["validator","composition.original_cache_scope",'"Cached acceptance is reported per original run, not as a fresh replay or a combined live cache."'],
["validator","context.exact_previous_edge",'if base == source:'],
["validator","context.unknown_edge_rejected",'require(binding is not None, "Extension base lacks an exact checked-source context binding")'],
["validator","context.complete_git_comparison",'binding["behind_by"] == 0 and len(binding["complete_changed_paths"]) < 300'],
["validator","context.forbid_verification_changes",'not p.startswith(("lean/", "tools/", ".github/"))'],
["validator","context.four_fingerprints",'for field in ("source_tree_sha256", "registry_sha256", "verification_script_sha256",\n                  "verification_support_sha256"):'],
["validator","registry.unpinned_exact_digest",'report["registry_sha256"] == current_digest'],
["validator","registry.pinned_report_bytes",'sha256(raw) == pin["report_sha256"] and report["base"] == pin["report_base"]'],
["validator","registry.pinned_prose_only",'set(names) <= set(PINNED_REGISTRY_SCOPE_EDITS)'],
["validator","registry.previous_audit_scope",'set(names) <= set(known_projects) and not set(names) & set(report["endpoint_audits"])'],
["validator","registry.exact_reverse_prose",'git_blob(body.replace(current_string, original_string)) == edit["original_blob"]'],
["validator","snapshot.lake_tree_excluded",'dirs[:] = [name for name in dirs if name != ".lake"]'],
["validator","snapshot.no_symlink_input",'path.is_file() and not path.is_symlink()'],
["adapter","adapter.key_is_original",'"""Read original key material; never execute or regenerate an object/trace."""'],
["adapter","adapter.original_source_object_toolchain",'binding.get("object_sha256") == node["object"]["sha256"] and binding.get("toolchain") == TOOLCHAIN'],
["adapter","adapter.requires_original_trace",'require("trace_sha256" in binding'],
["adapter","adapter.requires_explicit_original_absence",'trace_digest is None and binding.get("trace_absence_explicitly_documented") is True'],
["adapter","adapter.first_original_mode",'if mode == "original_stored_key":'],
["adapter","adapter.second_original_mode",'require(mode == "original_bytes"'],
["adapter","adapter.canonical_validator_fixed",'check_identity(validator_path.read_bytes(), VALIDATOR, "validator")'],
["adapter","adapter.complete_snapshot",'snapshot_binding.get("input_git_blob_sha1") == snap["input_git_blob_sha1"]'],
["adapter","adapter.actual_rules_only",'rules.get("mode") == "rules-only" and rules.get("status") == "passed"'],
["adapter","adapter.rules_no_other_phases",'all(rules["phases"][p]["status"] == "not-run" for p in ("build", "kernel_replay", "axioms"))'],
["adapter","adapter.same_rules_source_commit",'rules.get("source_commit") == snapshot_binding["source_commit"]'],
["adapter","adapter.fixed18_delta",'set(sources) - set(prior_sources) == set(original["selected"])'],
["adapter","adapter.same19_sources",'sources.get(module) == node["source"]["sha256"]'],
["adapter","adapter.exact_evidence_base",'"base": previous["source_commit"], "source_commit": snapshot_binding["source_commit"]'],
["adapter","adapter.separate_integration_parent",'"prospective_integration_base": context["prospective_integration_base"]'],
["adapter","adapter.replay_reuse_label",'"method": "exact-original-same-object-replay-reuse"'],
["adapter","adapter.not_canonical_build_run",'"canonical_verifier_script_executed_for_build_replay_audits": False'],
["adapter","adapter.full_composition_still_pending",'"function": "validate_composition(root, authentic_full_baseline, ordered_original_extensions_plus_candidate, True)"']
];
for(const [role,id,needle] of assertions) has(role,id,needle);
check("phase.no_key_origin_or_trace_check",!/\btrace\b|\bledger\b|\bproducer\b/.test(fn("validator","validate_phases")));
check("adapter.no_current_mode",!fn("adapter","accepted_key").includes("NEWLY_DERIVED_CURRENT_CONTEXT_KEY"));
const trace=JSON.parse(T.historical_trace_report.body);
check("history.18rows",trace.rows.length===18);
check("history.13unknown",trace.rows.filter(x=>x.trace_state==="UNKNOWN_NOT_ASSERTED_ABSENT").length===13);
check("history.5documentary",trace.rows.filter(x=>x.status==="DOCUMENTARY_ABSENCE_RECONSTRUCTED_FROM_ORIGINAL_CLEAN_PREPARATION").length===5);
check("history.zero_stored_keys",trace.key_contract.original_stored_keys_recovered_for_these18===0&&trace.rows.every(x=>x.original_stored_replay_key_recovered===false));
check("history.zero_explicit_trace_observations",trace.counts.original_explicit_trace_observations===0);
check("history.no_global_ledger_claim",trace.historical_ledger.claim_scope==="Only this immutable ledger was checked; no all-history absence claim.");
const prior=JSON.parse(T.original_review_decision.body);
check("prior.closed_local_only",prior.status==="LOCAL_RECORD_AND_CONTRACT_REVIEW_CLOSED_CANONICAL_INTEGRATION_PENDING");
check("prior.fixed7_scope",prior.scope.fixed_targets===7&&prior.scope.complete_provider_authorities===19&&prior.scope.full_audited_declarations===41&&prior.scope.explicit_arguments===393);
check("prior.original_review_reused",prior.static_checks===838&&prior.open_local_findings.length===0);
const template=JSON.parse(T.owner_context_template.body);
for(const field of ["prospective_integration_base","previous_report","rules_report","snapshot_binding"])check("owner.template.null."+field,template[field]===null);
check("owner.template.empty_key_material",Object.keys(template.key_material).length===0);
const directory=I.observation.adapter_directory.entries;
for(const [name,role] of [["adapt_original_evidence.py","adapter"],["INTERFACE.json","adapter_interface"],["CONTEXT_TEMPLATE.json","owner_context_template"],["HANDOFF.json","owner_handoff"],["README.md","owner_readme"]]){
 check("owner.cp584."+name,directory.find(x=>x.name===name)?.sha===T[role].identity.git_blob);
}
for(const record of I.observation.canonical_sources_at_checkpoint){
 const role=record.path==="tools/verify.py"?"canonical_verify":"validator";
 check("owner.cp584."+role,record.returned_sha===T[role].identity.git_blob&&sameId(record.identity,T[role].identity));
}
check("owner.exact2comments",I.observation.required_comments.length===2);
for(const c of I.observation.required_comments)check("owner.comment_identity."+c.id,sameId(H.ident(c.body),c.body_identity));
check("owner.bounded_page",I.observation.bounded_comment_scan.response_items===61&&I.observation.bounded_comment_scan.maximum_requested_items===100&&I.observation.bounded_comment_scan.page===1);
check("owner.no_extra_current_mode_file",!directory.some(x=>/current.*(?:key|context).*(?:result|receipt)|derived.current/i.test(x.name)));
const q18=JSON.parse(T.q18_count_additive.body), qr=JSON.parse(T.q18_count_receipt.body);
check("q18.subset212",q18.qualified_counts.terminal_reflexivity_body_subset===212);
check("q18.complete218",q18.qualified_counts.complete_body_assertions===218);
check("q18.six_extra",q18.qualified_counts.recursive_funext_bodies===5&&q18.qualified_counts.constructor_bodies===1&&q18.extra_assertions.length===6);
check("q18.sum",q18.qualified_counts.terminal_reflexivity_body_subset+q18.qualified_counts.recursive_funext_bodies+q18.qualified_counts.constructor_bodies===q18.qualified_counts.complete_body_assertions);
check("q18.same_source",q18.selected.source.git_blob==="d040c1ba3f97fd44da1d31314401dd93cad71e9d");
check("q18.same_public",q18.selected.public.git_blob==="d1d6ae29330a5ee800068a822cc2edd8c1a5e6c8");
check("q18.same_full",q18.selected.full.git_blob==="05a4b703bfb605468ca26f6a15df952a498eec5c");
check("q18.no_replacement_or_rerun",qr.source_audit_replacement===false&&qr.historical_reports_replaced===false&&qr.proof_reruns===0);
check("q18.receipt_binds_additive",sameId(qr.correction,T.q18_count_additive.identity));
return {schema:"P196.R295.FIXED7_INDEPENDENT_SOURCE_DATA_CHECKS.v1",
 status:rows.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"OBSERVER_OR_INPUT_FINDING",
 counts:{checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},
 checks:rows,
 scope:"Literal source/contracts/identity and bounded owner-document comparisons. No Python adapter, canonical validator, Lean, object decode or proof execution.",
 execution:{host:0,native:0,provider:0,adapter:0,validator:0,source_object_replay:0,ref:0,branch:0}};
