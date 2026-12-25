function validateRestoration(inputs,H){
const checks=[],J=JSON.parse;
const canonical=v=>Array.isArray(v)?v.map(canonical):v!==null&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
function check(name,ok){checks.push({name,passed:!!ok});}
const c=J(inputs.contract),s=inputs.helper,core=J(inputs.core509),prior=J(inputs.core506),
  members=J(inputs.members),a=J(inputs.authority),report=J(inputs.report),
  man=J(inputs.source_manifest),rows=J(inputs.restored_rows);
const paths={"accepted506_core.json":"core506","accepted509_core.json":"core509",
"original37_source_manifest.json":"source_manifest","original506_members.json":"members",
"original_acceptance.json":"report","original_acceptance_validator.py":"original_validator",
"original_authority.json":"authority",
"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseSevenTwelveOneEdges.lean":"new_edges_source",
"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwelveOnePhaseSeven.lean":"new_phase7_source",
"source_text/P196/UniformCapLeftTailDynamics/RootEightOpeningThirteenTwelveFront.lean":"new_opening_source"};
for(const[p,k]of Object.entries(paths)){const pin=c.input_files[p];
check("Exact input "+p,!!pin&&H.sha256(inputs[k])===pin.sha256&&H.utf8(inputs[k]).length===pin.bytes);}
check("All contract inputs accounted for",eq(Object.keys(paths).sort(),Object.keys(c.input_files).sort()));
check("Helper binds exact contract",s.includes('CONTRACT_SHA="'+H.sha256(inputs.contract)+'"'));
check("Restoration schema",c.schema==="p196-native37-three-object-restoration-contract/v1");
check("Only three new-source compilations authorized",c.accepted_source_compilations_authorized===3&&c.prior506_compilations_authorized===0);
check("No replay, new acceptance, or audit process",c.official_replays_authorized===0&&c.new_acceptances_authorized===0&&c.new_endpoint_audit_processes_authorized===0);
check("Core identities",H.sha256(inputs.core506)===c.core506_sha256&&H.sha256(inputs.core509)===c.core509_sha256);
check("Exact506 prefix",core.pairs.length===509&&prior.pairs.length===506&&eq(core.pairs.slice(0,506),prior.pairs));
check("Exact ordered three-tuple suffix",c.original_new3.length===3&&eq(c.original_new3,core.pairs.slice(506)));
check("Unique509 modules",new Set(core.pairs.map(r=>r.module)).size===509);
check("Original native pass totals",core.individual_passes===3&&core.individual_endpoint_audits===6&&core.whole_original_gate_passed===false);
check("Original failed gate honestly retained",a.original_gate.body_available===false&&a.original_gate.body_reconstructed===false&&a.original_gate.failed_count===3&&a.original_gate.blocked_count===30&&a.original_gate.whole_gate_passed===false);
check("Unavailable historical bodies not fabricated",a.missing_bodies_are_not_fabricated_or_relabelled===true&&a.new_restoration_manifest_is_distinct_from_original_native_checkpoint===true&&c.original_gate_body_required===false);
check("Authority core/gate bindings",a.core506_sha256===c.core506_sha256&&a.core509_sha256===c.core509_sha256&&a.original_gate.sha256===core.original_gate_receipt_sha256);
check("Original report exact",H.sha256(inputs.report)===c.acceptance_report_sha256&&a.original_acceptance_report_sha256===c.acceptance_report_sha256);
check("Original executed validator exact",H.sha256(inputs.original_validator)===a.actual_validator_sha256&&a.actual_validator_sha256==="84c42d985e2d7a0b4c7e5165934cb795b642a837538b52136dbb2d88c9a9056e");
check("Preserved4321 validation result",report.status==="PASS"&&report.check_count===4321&&report.accepted_count===509&&report.new_passes===3&&report.new_endpoint_audits===6&&report.failed===3&&report.blocked===30);
check("Preserved actual execution",a.actual_validation.exit_code===0&&a.actual_validation.chunk==="011e01"&&a.actual_validation.checks===4321);
check("Original validator ran no proof",report.source_compilations===0&&report.object_replays===0&&report.endpoint_audits_executed===0&&report.archive_reads===0);
check("Original controller/plan/intake pins",a.original_controller_commit===core.original_controller_commit&&a.original_plan_sha256===core.original_plan_sha256&&a.original_intake_sha256===core.original_intake_sha256);
check("Recorded remote-copy inquiry",a.remote_copy_inquiry.endsWith("8073920352")&&c.first_check_existing_remote_copy===true);
const expected=new Map();
for(const r of prior.pairs)for(const[k,e]of [["source",".lean"],["object",".olean"]]){
const rel=r.module.replaceAll(".","/")+e;expected.set("lean/"+rel,{relative:rel,sha256:r[k+"_sha256"],kind:k,module:r.module});}
check("Exactly1012 selected members",members.length===1012&&new Set(members.map(r=>r.path)).size===1012&&new Set(members.map(r=>r.relative)).size===1012);
for(const r of members){const e=expected.get(r.path);check("Member "+r.path,!!e&&r.relative===e.relative&&r.sha256===e.sha256&&r.kind===e.kind&&r.module===e.module&&Number.isSafeInteger(r.bytes)&&r.bytes>0&&Number.isSafeInteger(r.compressed_bytes)&&r.compressed_bytes>=0&&/^[0-9a-f]{8}$/.test(r.crc32));}
check("Prior payload bytes",members.reduce((n,r)=>n+r.bytes,0)===285454177&&c.selected_original_members.regular_bytes===285454177);
check("Original ZIP identity",c.original36_archive.id===17860712870&&c.original36_archive.bytes===153528871&&c.original36_archive.sha256==="c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1");
check("Original source selection",man.accepted_count===506&&man.targets.length===36&&man.endpoint_audit_count===83);
const names=["new_edges_source","new_phase7_source","new_opening_source"],available=new Set(prior.pairs.map(r=>r.module));let audits=0;
for(let i=0;i<3;i++){const r=c.original_new3[i],t=inputs[names[i]],info=H.inspectLeanSource(t),q=man.targets.find(x=>x.module===r.module);
check("Original source "+r.module,H.sha256(t)===r.source_sha256);
check("Original imports "+r.module,eq(info.imports,r.imports));
check("Source manifest "+r.module,!!q&&q.source_sha256===r.source_sha256&&q.source_utf8_bytes===H.utf8(t).length&&eq(q.imports,r.imports)&&eq(q.endpoints,info.audits));
check("Available import objects "+r.module,r.imports.every(d=>!d.startsWith("P196.")||available.has(d)));available.add(r.module);audits+=info.audits.length;}
check("Original embedded six audit statements",audits===6);
check("New rows exact core projection",rows.length===509&&eq(rows.map(r=>({imports:r.imports,module:r.module,object_sha256:r.object_sha256,source_sha256:r.source_sha256})),core.pairs));
for(const r of rows)check("Canonical new metadata paths "+r.module,r.source_relative===r.module.replaceAll(".","/")+".lean"&&r.object_relative===r.module.replaceAll(".","/")+".olean");
check("New metadata distinguishes original authority",rows.slice(0,506).every(r=>r.acceptance_authority.kind==="ORIGINAL36_ACCEPTED506")&&rows.slice(506).every(r=>r.acceptance_authority.kind==="ORIGINAL_NATIVE37_ACCEPTED"&&r.acceptance_authority.original_gate_body_available===false&&r.acceptance_authority.report_sha256===c.acceptance_report_sha256));

check("Original limits function literally preserved",H.extract(inputs.original_builder,"limits").trim()===H.extract(s,"limits").trim());
check("Exact declared limits",eq(c.unchanged_limits,{address_space_bytes:8589934592,cpu_affinity_slots:1,cpu_seconds:1200,lean_threads:1,wall_seconds:1200}));
check("Original process limits and timeout",s.includes("stderr=subprocess.STDOUT,preexec_fn=limits,timeout=1200)")&&inputs.original_builder.includes("preexec_fn=limits, timeout=1200)"));
check("Original compile command shape",s.includes('command=[str(lean),"-j1","-o",str(obj),str(source)]')&&inputs.original_builder.includes("('compile', [str(LEAN), '-j1', '-o', str(source.with_suffix('.olean')), str(source)])"));
check("Original cwd and Lean environment semantics",s.includes('env=dict(os.environ,LEAN_PATH=str(root),LEAN_SYSROOT=str(runtime/"lean4"),LEAN_NUM_THREADS="1")')&&s.includes("subprocess.run(command,cwd=root,env=env")&&H.extract(inputs.original_runner,"read_plan").includes('LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1"'));
check("Original exact absolute paths",c.original_runtime_path==="/dev/shm/p196-native-runtime36"&&c.original_work_path==="/dev/shm/p196-exact506-completion37"&&s.includes('str(work)==contract["original_work_path"]')&&s.includes('str(runtime)==contract["original_runtime_path"]'));
const markers=[
'require(not work.exists(),"Recovery output must be fresh")',
'for other in [HERE.resolve(),runtime,archive,runtime_manifest]:',
'separate(work,other)',
'receipt={"schema":"p196-native37-original-object-restoration/v1","status":"INCOMPLETE"',
'require(not obj.exists() and not obj.is_symlink(),"No recovery restart or existing object")',
'receipt["accepted_source_compilation_attempts"]+=1',
'rec["observed_object_sha256"]==row["object_sha256"]',
'require(rec["status"]=="MATCHED_ORIGINAL_OBJECT",',
'available.add(row["module"]);context_check(root,pairs,available)',
'require(receipt["accepted_source_compilations"]==receipt["accepted_source_compilation_attempts"]==3,',
'except BaseException as exc:',
'receipt.update(status="RECOVERY_FAILED_STOP",error_class=type(exc).__name__,',
'"original_gate_body_available":False,"original_acceptance_revalidated_by_this_run":False',
'"official_replays":0,"new_acceptances":0,',
'"new_endpoint_audit_processes":0,"prior506_compilations":0,',
'"kind":"RECOVERED_EXISTING_OBJECT_BYTES_NOT_NEW_ACCEPTANCE"',
'destination.chmod(0o444)',
'put(root/rel,source.read_bytes()).chmod(0o444)',
'obj.chmod(0o444)',
'require(actual_sources==expected_sources and actual_objects==expected_objects,',
'require(not p.is_symlink(),"Symlink in recovered proof closure")',
'with archive.open(info,"r") as source,destination.open("xb") as out:',
'count<=row["bytes"]',
'require(count==row["bytes"] and observed.hexdigest()==row["sha256"],',
'require(not info.flag_bits&1 and not stat.S_ISLNK(info.external_attr>>16),',
'safe_name(info.filename[:-1] if info.is_dir() else info.filename)',
'require(seen==set(declared)|implicit,"Runtime member set differs")',
'require(root in target.parents,"Runtime link escapes root")',
'require(regular_bytes==1829387837,"Runtime byte total differs")',
'require(stat.S_IMODE(mode)==r["mode"],"Runtime mode differs: "+rel)',
'pin(root/"lean4/bin/lean",LEAN_SHA,8880)',
'for key in list(env):','del env[key]'];
for(const x of markers)check("Required boundary "+x,s.includes(x));
check("Single subprocess site; no shell/eval hooks",(s.match(/subprocess\.run\(/g)||[]).length===1&&!/\b(eval|exec|compile|import_module)\s*\(|shell\s*=\s*True|os\.system|subprocess\.(Popen|call|check_call|check_output)/.test(s));
check("No checker or generic proof gate call",!s.includes("official_kernel_replay")&&!s.includes("gate_targets(")&&!s.includes("lean4checker"));
check("One call per original new row",s.includes('compile_one(root,runtime,row,logs/(row["module"]+".compile.log"),receipt)')&&(s.match(/compile_one\(/g)||[]).length===2&&!/\bwhile\b|retry\(/.test(s));
check("Final success only after exactly three matches",s.indexOf('status="RESTORED_EXACT_ORIGINAL_NATIVE37_OBJECTS"')>s.indexOf('require(receipt["accepted_source_compilations"]==receipt["accepted_source_compilation_attempts"]==3'));
check("All pinned inputs before output creation",s.indexOf('for rel,p in contract["input_files"].items():')<s.indexOf('work.mkdir(parents=True)'));
check("Incomplete receipt precedes operations",s.indexOf('atomic_json(work/"recovery_receipt.json",receipt)')<s.indexOf('receipt["runtime"]=runtime_check(runtime,runtime_manifest)'));
check("Attempt persisted before launch",s.indexOf('receipt["accepted_source_compilation_attempts"]+=1')<s.indexOf('process=subprocess.run('));
const failed=checks.filter(r=>!r.passed);return{schema:"p196-three-object-restoration-independent-source-validation/v1",status:failed.length?"FAIL":"PASS",execution_context:"CLOUD_V8_TEXT_AND_JSON_ONLY",check_count:checks.length,checks,failed,source_execution:false,python_ast_or_import:false,archive_or_object_reads:0,compiler_calls:0,official_replays:0,new_acceptances:0};
}