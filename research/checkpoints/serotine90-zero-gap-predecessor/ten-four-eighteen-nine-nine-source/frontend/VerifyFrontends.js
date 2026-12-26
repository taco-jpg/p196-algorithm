function verifyNative9Frontends(input,U){
 const checks=[];function ck(name,p){checks.push({name,passed:!!p});if(!p)throw Error(name);}
 const c=JSON.parse(input.constants.slice(input.constants.indexOf("r'''")+4,input.constants.lastIndexOf("'''")));
 ck("frozen constants identity",U.rawIdentity(U.utf8Encode(input.constants)).computed_git_blob==="4cf5a16158f20ed030caee01a5e9440144c8706b");
 ck("preflight frozen identity",U.rawIdentity(U.utf8Encode(input.preflight)).computed_git_blob==="464e836c50a99a20a76f6d52d3ca08e9d287a66c");
 ck("runner frozen identity",U.rawIdentity(U.utf8Encode(input.runner)).computed_git_blob==="41b81d14372d8f1bf6640ba02086eb8eb4ed8ae4");
 ck("nine source rows",input.sources.files.length===9);ck("nine audit rows",input.audits.files.length===9);
 for(const r of input.sources.files){ck("source identity "+r.module,U.rawIdentity(U.utf8Encode(r.source)).computed_git_blob===c.APPLICATION_BLOBS[r.module]);for(const e of c.APPLICATION_ENDPOINTS[r.module])ck("full source boundary "+e,r.source.split(c.APPLICATION_PUBLIC_TYPES[e]+" := by").length===2);}
 for(const r of input.audits.files){const a=c.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===r.module);ck("audit identity "+r.module,U.rawIdentity(U.utf8Encode(r.source)).computed_git_blob===a.git_blob);ck("header list "+r.module,JSON.stringify(r.full_example_headers)===JSON.stringify(a.full_example_headers));for(let i=0;i<r.endpoints.length;i++){const e=r.endpoints[i],header=c.APPLICATION_PUBLIC_TYPES[e].replace(/^theorem\s+[A-Za-z0-9_]+/,"example");ck("full audit boundary "+e,r.full_example_headers[i]===header&&r.source.split(header+" := by").length===2);}}
 const args=[8,0,10,10,23,9,9,9,9,24,9];ck("eleven full argument counts",JSON.stringify(c.APPLICATION_AUDITS.map(e=>c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]))===JSON.stringify(args)&&args.reduce((a,b)=>a+b,0)===120);
 const p=input.preflight,a=input.runner;
 for(const [name,literal]of Object.entries({
   exact_manifest:'assert manifest == t.expected_manifest(core_blob, base)',
   exact_twelve:'assert changed == exact_paths',
   actual_single_parent:'assert git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]',
   null_base_only:'assert old_manifest == comparison and old_manifest["base_commit"] is None',
   exact_registry:'"d50adf71c456631fdd17ad57ab93c56072a39f2a"',
   complete_source_rows:'assert set(row) == {"module", "path", "canonical_path", "git_blob", "bytes"}',
   absent_fresh_products:'assert not (root / path).exists() and not (root / path).is_symlink(), path',
   helper_identities:'assert t.git_blob(raw) == blob, name',
   source_syntax:'ast.parse(raw.decode("utf-8"), filename=name)',
   complete_literal_types:'source.count(header + " := by") == 1',
   base_controls:'["git", "diff", "--exit-code", base, "HEAD", "--", *protected]'}))ck("preflight "+name,p.includes(literal));
 for(const [name,literal]of Object.entries({
   full_contract:'assert manifest == t.expected_manifest(core_blob, manifest["base_commit"])',
   helper_identity:'manifest["helper_blobs"]["run_imported_audits.py"]',
   exact_73_modules:'len(modules) == len(set(modules)) == 73',
   exact_511_products:'len(products) == len(set(products)) == 511',
   full_header:'source.count(header + " := by") == 1',
   only_import_compile:'command = ["lake", "env", "lean", str(local)]',
   owned_process_group:'stderr=subprocess.STDOUT, start_new_session=True)',
   sixty_second_bound:'process.communicate(timeout=min(60, remaining))',
   failure_output:'log_path.write_bytes(output)',
   no_success_timeout:'assert not timed_out and process.returncode == 0',
   no_success_residual_group:'assert not cleanup.get("unexpected_residual_group", False)',
   full_preservation:'assert after == before and ledger_after == ledger_before',
   atomic_receipt:'pending.replace(receipt_path)',
   failure_receipt:'receipt["status"] = "FAILED_CLOSED"',
   failure_snapshot:'receipt["failure_snapshot_error"]',
   zero_existing_builds:'"accepted_input_compilations": 0',
   zero_replays:'"kernel_replay_invocations": 0',
   schema:'p196-ten-four-eighteen-nine-native9-full-imported-audits-v1',
   status:'ALL_ELEVEN_FULL_IMPORTED_EXAMPLES_PASSED'}))ck("audit "+name,a.includes(literal));
 ck("single native command form",a.split('command = ["lake", "env", "lean", str(local)]').length===2&&!/["'](?:build|--run|--kernel-replay)["']/.test(a));
 ck("three required full receipt field names",["all511_product_fingerprints_before","all511_product_fingerprints_after","full_example_count"].every(x=>a.includes('"'+x+'"')));
 ck("no provider access",![p,a].some(x=>/requests\.|urlopen|api\.github|curl|wget/.test(x)));
 return {schema:"p196-native9-frontend-source-checks-v1",status:"SOURCE_CONTRACT_CHECKS_PASSED",checks,check_count:checks.length,python_execution:false,native_execution:false,provider_access:false,qualification:"Exact-source identity and literal contract checks only. Full-host independent review and actual Python/Lean execution remain required."};
}