function inspectHostedSingleton(I,H){
 const B=k=>I.bodies[k].body,checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const r=B("runner"),w=B("workflow"),d=B("driver"),M=JSON.parse(B("manifest")),cache=JSON.parse(B("cache")),prior=JSON.parse(B("original_result")),oldM=JSON.parse(B("baseline_manifest")),p=M.providers[0];
 ck("all_full_input_identities",Object.values(I.bodies).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.sha256===x.identity.sha256&&h.bytes===x.identity.bytes;}),"Whole exact input bodies.");
 ck("manifest_pinned_in_runner",r.includes('EXPECTED_MANIFEST = "'+H(B("manifest")).git_blob+'"'),"Exact manifest hash.");
 ck("three_controller_pins_in_workflow",["runner","manifest","cache"].every(k=>w.includes(H(B(k)).git_blob)),"Runner/manifest/cache checks before restoration.");
 ck("six_global_helpers_literal",r.includes(I.copied_helpers)&&B("baseline_runner").includes(I.copied_helpers),"now/identity/file_identity/require_identity/write_json/NoRedirect.");
 ck("five_nested_helpers_literal",Object.values(I.copied_nested).every(s=>r.includes(s)&&B("baseline_runner").includes(s)),"api_json/get_blob/artifact_file/unchanged/command reused byte-for-byte.");
 ck("driver_entire_literal",H(d).git_blob==="4d3d5a3e835caa1521d575ae812e5a874f4362e7"&&M.driver.identity.git_blob===H(d).git_blob,"Existing reviewed three-gate driver.");
 ck("one_driver_invocation",r.split('command("existing-three-gate-driver",').length-1===1&&!r.includes('command("compile",'),"Wrapper invokes only the existing driver once.");
 ck("strict_trust1_driver",d.split('"--trust=1"').length-1===2&&d.split('"-DwarningAsError=true"').length-1===2&&d.split('"-DElab.async=false"').length-1===2,"New source and complete imported audit remain strict.");
 ck("same_object_official_replay",d.includes('run("official-replay",[str(checker),"--verbose",m["module"]])')&&d.includes('protected.append((str(obj),oid))')&&d.includes('if ca!=aa: raise RuntimeError("Axioms differ after import")'),"Same new object; exact endpoint/axiom equality.");
 ck("exact_original_resource_caps",M.limits.target_cpu_seconds===180&&M.limits.target_wall_seconds===210&&M.limits.target_address_space_bytes===8589934592&&d.includes('resource.setrlimit(resource.RLIMIT_CPU,(180,180))')&&d.includes('p.wait(timeout=210)')&&d.includes('(8589934592,8589934592)'),"No target limit increase.");
 ck("allowed_axioms_exact",JSON.stringify(M.allowed_axioms)===JSON.stringify(["propext","Classical.choice","Quot.sound"])&&d.includes('["propext","Classical.choice","Quot.sound"]'),"Unchanged accepted axiom set.");
 ck("one_provider",M.providers.length===1&&p.module==="P196.Foundations.LychrelDigitSums"&&JSON.stringify(p.imports)==='["Std"]',"Only accepted Foundation in the new overlay.");
 const fr=prior.accepted_providers.find(x=>x.module===p.module),op=oldM.providers.find(x=>x.module===p.module);
 ck("Foundation_source_object_trace_exact",["source","object","trace"].every(k=>p[k].sha256===fr[k].sha256&&p[k].bytes===fr[k].bytes&&p[k].git_blob===fr[k].git_blob&&p[k].sha256===op[k].sha256),"Same three original accepted members.");
 ck("Foundation_original_acceptance",JSON.stringify(p.accepted_receipt)===JSON.stringify(fr)&&fr.recompiled===false&&fr.replayed===false,"Restoration receipt is preserved literally.");
 ck("provider_trace_key_unchanged",p.object_trace_key===op.object_trace_key&&r.includes('trace_key = hashlib.sha256(M["toolchain"].encode())')&&r.includes('trace_key.hexdigest() != provider["object_trace_key"]'),"Original toolchain/object/trace key authenticated.");
 ck("original_artifact_and_RESULT",M.donor.run_id===52501904599&&M.donor.artifact.id===18135378743&&M.donor.artifact.digest===I.donor_metadata.digest&&M.donor.original_result.git_blob===H(B("original_result")).git_blob,"Exact original hosted donor; original failure status retained.");
 ck("original_metadata_readonly",r.includes('api_json("GET", "/actions/artifacts/18135378743", "original-donor")')&&r.includes('if method != "GET" or payload is not None'),"Only fixed read-only artifact metadata request.");
 ck("raw_members_and_receipts_authenticated",r.includes('require_identity(actual, rows[0][kind], "original accepted Foundation " + kind)')&&r.includes('require_identity(actual, original_sums[pin["artifact_path"]], "original checksum " + kind)')&&r.includes('dest.chmod(0o444)'),"Raw identity plus original receipt/checksum; read-only copies.");
 ck("checker_copied_not_built",M.checker.executable.git_blob===prior.checker.executable.git_blob&&r.includes('shutil.copyfile(checker_input, executable)')&&!r.includes('lake build'),"Exact historical official executable.");
 ck("runtime_original_pins",JSON.stringify(M.runtime_pins)===JSON.stringify(oldM.runtime_pins)&&r.includes('require_identity(file_identity(path), M["runtime_pins"][name], "original runtime " + name)'),"Exact Lean4.19 executable and precompiled Std.");
 const expected=[[M.target.source,"GrowingZeroLowNineTail-source"],[M.target.audit,"GrowingZeroLowNineTail-audit"],[M.driver.identity,"existing-three-gate-driver"],[M.donor.original_result,"original-main14-result"]].map(([pin,label])=>({...pin,labels:[label],path:pin.git_blob+".txt"}));
 ck("exact_four_cache_entries",JSON.stringify(cache.entries)===JSON.stringify(expected)&&cache.entries.length===4,"Actual label/path/value order matches runtime constructor.");
 ck("cache_identity",H(B("cache")).git_blob===M.input_cache.index.git_blob&&M.input_cache.expected_entries===4,"Cache index is bound by manifest and workflow.");
 ck("target_source_and_full_audit_literal",M.target.source.git_blob===H(B("target_source")).git_blob&&M.target.audit.git_blob===H(B("target_audit")).git_blob&&M.target.source.git_blob==="6211bb68c1ce4ef7f1cf33c92aa7c2d0c1a5b94e"&&M.target.audit.git_blob==="52b60ee25f238017476e953d75ccc6d92edcca69","Unchanged selected theorem and complete audit.");
 ck("target_exact_imports",JSON.stringify(B("target_source").match(/^import .+$/gm))==='["import P196.Foundations.LychrelDigitSums"]'&&JSON.stringify(B("target_audit").match(/^import .+$/gm))==='["import P196.Direct196Nongrowth.GrowingZeroLowNineTail"]',"No unbound additional provider.");
 ck("three_full_endpoints",M.target.axiom_endpoints.length===3&&M.target.axiom_endpoints.every(n=>B("target_audit").includes("#print axioms "+n)),"Exact three audited public endpoints.");
 ck("empty_additional_accepted_list",r.includes('"accepted_new_modules": [], "source_commit": source_commit,')&&r.includes('"provider_count": 1,'),"No silent286-provider or pending-module admission.");
 ck("whole_successful_stage_requirements",r.includes('["compile", "official-replay", "imported-full-audit"]')&&r.includes('if obj_pin["bytes"] <= 0:')&&r.includes('child.get("status") != "PASS"'),"No process return code alone is accepted as proof.");
 ck("failure_and_original_result_preserved",r.includes('result["original_native_result"]')&&r.includes('result["native_stages"] = child.get("stages", [])')&&w.includes("if: always()"),"Complete failed/partial driver receipts uploaded.");
 ck("tokens_excluded_from_child_environments",r.includes('if "TOKEN" not in key and key not in ("LEAN_PATH", "LEAN_SYSROOT")')&&d.includes('if "TOKEN" not in k and k not in ("LEAN_PATH","LEAN_SYSROOT")'),"Existing authentication handling retained.");
 let forward=B("baseline_workflow");
 for(const p of I.workflow_delta.patches){if(forward.split(p.before).length-1!==p.count)throw Error(p.label);forward=forward.split(p.before).join(p.after);}
 let inverse=forward;
 for(const p of [...I.workflow_delta.patches].reverse())for(const at of [...p.after_positions].reverse()){if(inverse.slice(at,at+p.after.length)!==p.after)throw Error("inverse "+p.label);inverse=inverse.slice(0,at)+p.before+inverse.slice(at+p.after.length);}
 ck("17_workflow_changes_reversible",I.workflow_delta.patches.length===17&&forward===w&&inverse===B("baseline_workflow"),"Exact forward and inverse bytes.");
 for(const[key,re]of[["permissions",/permissions:\n[\s\S]*?(?=concurrency:)/],["concurrency",/concurrency:\n[\s\S]*?(?=jobs:)/],["branch_trigger",/on:\n[\s\S]*?(?=permissions:)/]]){
  ck("workflow_"+key+"_unchanged",w.match(re)?.[0]===B("baseline_workflow").match(re)?.[0],"Original current workflow block.");
 }
 ck("unchanged_existing_auth_and_actions",['actions/checkout@v4','actions/download-artifact@v4','actions/upload-artifact@v4','persist-credentials: false','github-token: ${{ github.token }}','P196_BLOB_TOKEN: ${{ github.token }}','4e745b036b1b79a11c88efd607032cf10bf81ed51eada7a8428078975cb26727'].every(s=>w.includes(s)&&B("baseline_workflow").includes(s)),"No new credential route or action provider.");
 ck("G15_unknown_retained",M.previous_local_attempt.status==="UNKNOWN_AFTER_TRANSPORT_DISCONNECT"&&r.includes('"previous_local_attempt": M["previous_local_attempt"]'),"No inferred local result.");
 ck("no_execution_or_ref_mutation",I.native_calls===0&&I.parser_calls===0&&I.activation===0&&I.ref_mutations===0,"Static preparation only.");
 return{schema:"p196.hosted-singleton-first.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass),native_calls:0,parser_calls:0};
}
