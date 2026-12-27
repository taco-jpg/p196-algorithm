function reviewFivePrefixRepair(I,H) {
  const checks=[], cases=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const C=(name,pass,detail)=>{const c={name,pass:pass===true};if(detail!==undefined)c.detail=detail;checks.push(c);};
  const pin=x=>H(x);
  const prefix="research/checkpoints/actual196-five-exterior-union93-native-preparation";
  const oldPrefix="research/checkpoints/actual196-eight-exterior-native-preparation/";
  const oldFrame='"'+oldPrefix+'"',newFrame='CACHE_PREFIX.rsplit("/", 1)[0] + "/"';
  const core=I.core.sha, retired=I.retired.sha;
  C("actual_core_single_retired_parent",I.core.parents.length===1&&I.core.parents[0].sha===retired&&retired==="f9f0fc023b94713c08aa1613de8035c510c055cb");
  C("actual_source_core_tree",core==="4e3174148eb7e538a2de58eabcfe271217f59181"&&I.core.tree.sha==="ec67a5abe566135dba8be24fbfdcd6fc2b403aa3");
  C("measured_original_zero_native",I.failure.identity.run_id===52126853777&&I.failure.identity.job_id===161184289427&&I.failure.native_stage_count===0&&I.failure.accepted_module_count===0&&I.failure.partition.unattempted.length===5);
  C("original_and_saved_parser_closed",I.access.original_terminal.state==="CLOSED_SPENT1"&&I.access.original_terminal.requests===1&&I.access.saved_parser.state==="CLOSED_SPENT1"&&I.access.saved_parser.invocations===1);
  const mods=I.delta.filter(d=>d.before&&d.after),adds=I.delta.filter(d=>!d.before&&d.after),dels=I.delta.filter(d=>d.before&&!d.after);
  const allowedMods=["CONTROL_REVIEW_CONTRACT.json","CURRENT_FILE_PINS.json","READINESS.json","git_origin_cache.py","prepare_five_union93_gate.py"].map(n=>prefix+"/"+n).sort();
  C("exact_28_path_delta",I.delta.length===28&&mods.length===5&&adds.length===23&&dels.length===0);
  C("only_five_owned_modifications",eq(mods.map(d=>d.path).sort(),allowedMods));
  C("only_documentary_additions",adds.every(d=>d.path===prefix+"/CURRENT_REVISION.json"||d.path.startsWith(prefix+"/snapshot_prefix_repair/")));
  C("proof_audit_review_provider_scope_workflow_unchanged",I.delta.every(d=>!d.path.startsWith(".github/")&&!/\/(?:sources|reviews|origin-cache)\//.test(d.path)&&!d.path.endsWith(".lean")&&!d.path.endsWith(".lean.txt")&&!/\/(?:scope|PROVIDER_UNION93|ORIGIN_CACHE_BINDING|GIT_ORIGIN_CACHE_MANIFEST|TARGETS|FULL_PUBLIC_TYPES)\.json$/.test(d.path)));
  C("old_reader_guard_unique",I.oldReader.split(oldFrame).length===2);
  C("reader_exact_one_frame",I.reader===I.oldReader.replace(oldFrame,newFrame));
  C("reader_exact_inverse",I.oldReader===I.reader.replace(newFrame,oldFrame));
  C("reader_actual_pin",eq(pin(I.reader),{bytes:12748,sha256:"bb398b5331560db1cd1d8455830ebbb4e91d6eab0bd5db67683bab4d30924533",git_blob:"633010f34f82fb85064382abfb5e2d4d67b8b991"}));
  const row=p=>'"git_origin_cache.py": '+JSON.stringify(p,null,1).replace(/\n/g,"\n ");
  C("controller_old_reader_row_unique",I.oldController.split(row(pin(I.oldReader))).length===2);
  C("controller_exact_one_pin_row",I.controller===I.oldController.replace(row(pin(I.oldReader)),row(pin(I.reader))));
  C("controller_exact_inverse",I.oldController===I.controller.replace(row(pin(I.reader)),row(pin(I.oldReader))));
  C("controller_actual_pin",eq(pin(I.controller),{bytes:68739,sha256:"9fd6251dba34f118a4a6d3b8dea88e09d52dd9c3ece9dd621008ea7205e26570",git_blob:"e6d7b620481c7a9ffb622f1f6f3234a82ffb4a39"}));
  const funcs=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_0-9]+)\(/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)}));};
  const of=funcs(I.oldController),nf=funcs(I.controller);
  C("all_27_controller_callables_literal",of.length===27&&eq(of,nf));
  C("no_remaining_stale_executable_prefix",!I.reader.includes(oldPrefix)&&!I.controller.includes(oldPrefix));
  const fixed=I.reader.match(/^CACHE_PREFIX = "([^"]+)"$/m)?.[1];
  const derived=typeof fixed==="string"?fixed.slice(0,fixed.lastIndexOf("/"))+"/":null;
  C("fixed_current_prefix_with_trailing_slash",fixed===prefix+"/origin-cache"&&derived===prefix+"/");
  C("binding_current_cache_prefix_unchanged",I.cacheBinding.cache_prefix===fixed&&I.cacheBinding.snapshot_commit==="1c9ae13d38434de8392f238ac8e7f1f2f8008dc3");
  C("actual_200_entry_cache_subtree_literal",I.cachePath.leaf.sha==="7d2262131e0eb550ecdd435ce636425764a53529");
  const canonical=s=>typeof s==="string"&&s.length>0&&!/[\0\\:\n\r]/.test(s)&&!s.startsWith("/")&&s.split("/").every(p=>p!==""&&p!=="."&&p!==".."&&p!==".git");
  const origin=I.cacheBinding.manifest_origin, expected={bytes:1001051,sha256:"df75a40c5b70b5a7897c9faa615a4caa334dcbf240d0db6735ff2f8679f13d47",git_blob:"728588e00926b436d575ec9bbed64f26ec11f547"};
  const guard=(o,p)=>o.commit===I.cacheBinding.snapshot_commit&&canonical(o.path)&&o.path.startsWith(p)&&eq({bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob},expected);
  const tests=[
    ["old_guard_rejects_actual_five_origin",origin,oldPrefix,false],
    ["repaired_guard_accepts_actual_five_origin",origin,derived,true],
    ["old_eight_origin_rejected",{...origin,path:oldPrefix+"GIT_ORIGIN_CACHE_MANIFEST.json"},derived,false],
    ["sibling_prefix_suffix_rejected",{...origin,path:prefix+"-other/GIT_ORIGIN_CACHE_MANIFEST.json"},derived,false],
    ["missing_separator_rejected",{...origin,path:prefix+"GIT_ORIGIN_CACHE_MANIFEST.json"},derived,false],
    ["wrong_snapshot_commit_rejected",{...origin,commit:"0".repeat(40)},derived,false],
    ["wrong_byte_count_rejected",{...origin,bytes:origin.bytes+1},derived,false],
    ["wrong_sha256_rejected",{...origin,sha256:"0".repeat(64)},derived,false],
    ["wrong_git_blob_rejected",{...origin,git_blob:"0".repeat(40)},derived,false],
    ["parent_path_rejected",{...origin,path:prefix+"/../GIT_ORIGIN_CACHE_MANIFEST.json"},derived,false],
    ["absolute_path_rejected",{...origin,path:"/"+origin.path},derived,false],
    ["double_slash_rejected",{...origin,path:prefix+"//GIT_ORIGIN_CACHE_MANIFEST.json"},derived,false]
  ];
  for(const [name,record,pre,want] of tests){const actual=guard(record,pre);cases.push({name,origin:record,prefix:pre,expected:want,observed:actual});C(name,actual===want);}
  const contract=I.contract,old=I.oldContract;
  C("contract_schema_status_and_literals_preserved",contract.schema===old.schema&&contract.required_report_schema===old.required_report_schema&&contract.required_status===old.required_status&&eq(contract.required_literals,old.required_literals)&&eq(contract.freeze_fields,old.freeze_fields));
  C("contract_still_unbound_in_core",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===false&&contract.current_root_control===null&&contract.current_independent_control===null&&contract.activation_base===null);
  C("contract_actual_retirement_and_measured_run",contract.actual_preceding_retirement===retired&&contract.measured_runtime_repair?.failed_run===52126853777&&contract.measured_runtime_repair?.reader_frame_count===1&&contract.measured_runtime_repair?.controller_pin_frame_count===1);
  C("contract_fixed_counts",contract.new_module_count===5&&contract.new_endpoint_count===5&&contract.new_native_stages===15&&contract.old_module_count===93&&contract.legacy_module_count===6&&contract.legacy_graft_count===111);
  C("same_24_role_set",Object.keys(contract.roles).length===24&&eq(Object.keys(contract.roles).sort(),Object.keys(old.roles).sort()));
  for(const [role,p] of Object.entries(contract.roles)){
    const expectedPin=role==="controller"?{path:prefix+"/prepare_five_union93_gate.py",...pin(I.controller)}:role==="origin_cache_adapter"?{path:prefix+"/git_origin_cache.py",...pin(I.reader)}:old.roles[role];
    const actual=I.actualRoles.find(x=>x.role===role);
    C("literal_or_repaired_role_"+role,eq(p,expectedPin)&&actual?.actual_path?.leaf?.sha===p.git_blob&&actual.actual_path.leaf.size===p.bytes);
  }
  C("unchanged_manifest_cache_links",eq(I.currentPins.cache_links,I.oldPins.cache_links));
  C("manifest_reader_controller_pins",["git_origin_cache.py","prepare_five_union93_gate.py"].every(n=>{const a=I.currentPins.text_files.filter(x=>x.path===n);const p=pin(n==="git_origin_cache.py"?I.reader:I.controller);return a.length===1&&eq({bytes:a[0].bytes,sha256:a[0].sha256,git_blob:a[0].git_blob},p);}));
  C("readiness_current_runtime_pending",I.readiness.current_runtime_commit===null&&I.readiness.source_identity_binding_pending===true&&I.readiness.current_root_control===null&&I.readiness.current_independent_control===null&&I.readiness.native_executions===0&&I.readiness.ref_mutations===0);
  C("author_static_result_separate",I.author.checks_passed===168&&I.author.checks_failed===0&&I.author.python_or_lean_executions===0&&I.author.original_terminal_requests===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-root95-measured-prefix-repair-delta-review-v1",status:failed.length?"FAIL":"PASS_STATIC_DELTA_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.name),boundary_cases:cases,controller_callables:27,reviewed_commit:core,python_execution:false,native_execution:false,source_proof_reexecution:false,original_endpoint_requests:0,qualification:"Focused source and current-tree delta review of one measured prefix guard and its reader pin. Twelve guard cases are a JavaScript semantic model of unchanged path validation, not execution of Python, Lean, a solver, or the original job."};
}
