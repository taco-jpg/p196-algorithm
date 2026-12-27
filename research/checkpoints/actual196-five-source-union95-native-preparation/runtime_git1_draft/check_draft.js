function checkGit1Draft(I,R,H){
 const checks=[],check=(id,ok)=>{checks.push({id,passed:!!ok});if(!ok)throw Error(id);};
 const source=R.files["restore_received_git1.py"],C=JSON.parse(I.records.case.body),U=JSON.parse(I.records.union94.body),plan=JSON.parse(R.files["EXTRA_RECEIVED_GIT1_PLAN.json"]);
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const blocks=s=>{const m=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]));};
 check("unarmed-status",R.status==="PENDING_ACTUAL_VERIFIED_RECEIVED174"&&R.bound_plan===false);
 check("no-guessed-received-identities",["descriptor_origin","case_origin","carrier","receiver_identity"].every(k=>plan[k]===null));
 check("no-claimed-ready95-file",!("PROVIDER_UNION95.json"in R.files)&&R.read_addresses.length===0);
 check("single-plan-placeholder",(source.match(/^PLAN_PIN = None$/gm)||[]).length===1);
 check("block-before-plan-read",source.indexOf('require(type(PLAN_PIN) is dict')<source.indexOf('plan = read_pinned'));
 check("new-plan-distinct-from-git3",source.includes('here / "EXTRA_RECEIVED_GIT1_PLAN.json"')&&!source.includes('here / "EXTRA_PROVIDER_RESTORATION_PLAN.json"'));
 check("literal-receiver-validator",R.files["validate_received_originals.py"]===I.records.validator.body);
 check("literal-current-case",R.files["RECEIVED174_ORIGINAL_CASE.json"]===I.records.case.body);
 check("receiver-case-historical-unrequested-latch",C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.archive_latch.owner==="Root95");
 check("fixed-one-provider",C.providers.length===1&&C.providers[0].module==="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile");
 check("original-six-target-map",C.original_scope.targets.length===6&&C.original_scope.targets[0].module===C.providers[0].module);
 check("frozen-scope-full-equality",eq(C.original_scope,JSON.parse(I.records.original_scope.body)));
 check("frozen-scope-pin",pinEq(C.original_scope_pin,I.records.original_scope.pin));
 check("base94-unchanged",U.provider_count===94&&U.providers.length===94&&U.order.length===94&&U.source_object_files===188);
 check("original94-object-map",eq(C.expected_old_objects,Object.fromEntries(U.providers.map(r=>[r.module,{bytes:r.object.bytes,sha256:r.object.sha256}]))));
 check("accepted174-excluded-from-base94",!U.order.includes(C.providers[0].module));
 check("accepted174-exact-size",C.providers[0].object.bytes===2548208&&C.providers[0].object.bytes>2097152&&C.providers[0].object.bytes<=plan.limits.max_object_bytes);
 check("bounded-metadata-and-total",plan.limits.max_metadata_bytes===1048576&&plan.limits.max_total_bytes===8388608);
 check("restore-five-arguments",source.includes("def restore(here, context, evidence, cache, base_result):"));
 check("result-status-and-path",source.includes('"VERIFIED_RECEIVED_GIT1_DATA_ONLY"')&&source.includes('"EXTRA_RECEIVED_GIT1_RESULT.json"'));
 check("ready94-to95-counts",plan.provider_count_before===94&&plan.extra_provider_count===1&&plan.provider_count_after===95&&plan.source_object_files_before===188&&plan.source_object_files_added===2&&plan.source_object_files_after===190);
 const old=blocks(I.records.git3_installer.body),now=blocks(source);
 for(const n of ["require","sha","pins","no_duplicates","parse","relative","read_pinned","pair_pin","write_new"])check("literal-previous-installer-helper:"+n,old[n]===now[n]);
 for(const [id,needle]of Object.entries({
  current94_pair_identity:'row[role] == pair_pin(by[module][role])',
  original94_pair_identity:'pair_pin(original_context["dependencies"][module][role]) == pair_pin(row[role])',
  exact94_union_hash:'original_context["provider_union_sha256"] == BASE_UNION_PIN["sha256"]',
  fixed_descriptor:'descriptor["schema"] == "p196-verified-original-modules-receiving-v2"',
  receiver_process_boundary:'descriptor["received_original_requests"] == 1',
  canonical_key_boundary:'descriptor["canonical_keys"] == {module: None for module in MODULES}',
  full_type_custody:'descriptor["full_public_types"] == {row["module"]: row["full_type"] for row in case["providers"]}',
  accepted_record_custody:'descriptor["accepted_records"] == [row["accepted_record"] for row in case["providers"]]',
  historical_context:'descriptor["expected_old_objects"] == case["expected_old_objects"]',
  exact_member_roles:'set(origins) == expected_keys and len(origins) == 10',
  exact_member_path:'path == case_path.parent / "members" / relative(name)',
  duplicate_original_rejection:'name in wanted and name not in members',
  complete_member_hash:'pins(raw) == {field: origin[field] for field in',
  total_cap:'total <= MAX_TOTAL_BYTES',
  literal_validator_call:'output = validator.validate_original_members(case, members)',
  descriptor_verified_result:'output == descriptor["providers"]',
  actual_imported_files:'pair_pin(pins(path.read_bytes())) == base[dep][role]',
  no_overwrite:'with path.open("xb") as handle:',
  installed_readback:'pair_pin(pins(path.read_bytes())) == output[module][role]',
  no_trace_or_ledger:'not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json"))'
 }))check("runtime-guard:"+id,source.includes(needle));
 check("single-original-validator-call",(source.match(/validator\.validate_original_members\(case, members\)/g)||[]).length===1);
 check("no-endpoint-or-process-client",!/(?:^import .*\b(?:urllib|requests|subprocess)\b|^from (?:urllib|requests|subprocess)\b|\b(?:Popen|urlopen|os\.system)\s*\()/m.test(source));
 check("no-ref-workflow-mutation",!/(?:update_ref|create_branch|\.github\/workflows|git\/refs)/.test(source));
 check("actual-receiving-still-external",plan.production_intake_performed_by_this_preparation===false&&plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0);
 return {schema:"p196-five95-git1-draft-static-checks-v1",status:"STATIC_DRAFT_INTERFACE_PASS_ACTUAL_RECEIVER_PENDING",checks_passed:checks.length,checks_failed:0,checks,python_execution:false,native_execution:false,original_requests:0,opaque_payload_reads:0,current_runtime_approval:false};
}
