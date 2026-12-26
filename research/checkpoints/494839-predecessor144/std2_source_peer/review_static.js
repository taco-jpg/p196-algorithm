function std2Review(input,H){
  const checks=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,evidence)=>{const r={name,pass:!!pass};if(evidence!==undefined)r.evidence=evidence;checks.push(r);if(!r.pass)failures.push(r);};
  const blocks=s=>{const m=[...s.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*/gm)];return m.map((r,i)=>({name:r[2],kind:r[1],signature:r[0],full:s.slice(r.index,i+1<m.length?m[i+1].index:s.length).trimEnd(),start:r.index}));};
  const apply=(s,ops,reverse)=>{const rows=[];for(const [i,o]of(reverse?[...ops].reverse():ops).entries()){const before=reverse?o.after:o.before,after=reverse?o.before:o.after;const pass=s.slice(o.offset,o.offset+before.length)===before;rows.push({step:i,offset:o.offset,before,after,pass});if(!pass)throw Error("inverse mismatch "+i);s=s.slice(0,o.offset)+after+s.slice(o.offset+before.length);}return {text:s,rows};};
  const by=new Map(input.records.map(r=>[r.pin.git_blob,r])),get=k=>input.records.find(r=>r.key===k);
  const C=get("std2_controller").text,T=get("std2_tests").text,W=get("std2_workflow").text,B=get("std2_baseline_controller").text,BW=get("std2_baseline_workflow").text,SW=get("std2_streamed_workflow").text;
  const cfg=JSON.parse(get("std2_inputs").text),inv=JSON.parse(get("std2_inventory").text),d=JSON.parse(get("std2_controller_derivation").text),wd=JSON.parse(get("std2_workflow_derivation").text),idx=input.index.value,handoff=input.handoff.value;
  for(const [i,row]of idx.files.entries()){
    const r=by.get(row.git_blob);
    check("packet file "+i+" exists",!!r,row.path);
    if(r){check("packet file "+i+" full identity",eq(H.pin(r.text),{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256}),row.path);check("packet file "+i+" mode",row.mode==="100644",row.path);}
  }
  check("twenty unique packet paths",idx.files.length===20&&new Set(idx.files.map(r=>r.path)).size===20);
  check("handoff binds complete index",eq(handoff.packet.index,input.index.pin)&&handoff.packet.indexed_files===20);
  for(const r of input.records)check("cached full record identity "+r.key,eq(H.pin(r.text),r.pin),r.pin);
  const cb=blocks(C),bb=blocks(B),bm=new Map(bb.map(r=>[r.name,r]));
  check("controller exactly20 functions2classes",cb.filter(r=>r.kind==="def").length===20&&cb.filter(r=>r.kind==="class").length===2);
  const bodyRecords=cb.map(r=>({name:r.name,kind:r.kind,signature:r.signature,signature_pin:H.pin(r.signature),full:r.full,full_pin:H.pin(r.full),prior:bm.get(r.name)?{signature:bm.get(r.name).signature,signature_pin:H.pin(bm.get(r.name).signature),full:bm.get(r.name).full,full_pin:H.pin(bm.get(r.name).full)}:null}));
  for(const r of cb)check("complete original signature "+r.name,bm.has(r.name)&&r.signature===bm.get(r.name).signature);
  check("exact18 helper inventory",d.exact_helpers.length===18&&new Set(d.exact_helpers).size===18);
  for(const n of d.exact_helpers)check("complete unchanged helper "+n,cb.find(r=>r.name===n)?.full===bm.get(n)?.full);
  const changes=cb.filter(r=>r.full!==bm.get(r.name)?.full).map(r=>r.name);
  check("only four controller blocks changed",eq(changes,["download_toolchain","emit_retained_text","validate_scope","main"]),changes);
  const dlold=bm.get("download_toolchain").full,dlnew=cb.find(r=>r.name==="download_toolchain").full;
  const dlpatch=d.helper_corrections[0];check("toolchain old fragment occurs once",dlold.split(dlpatch.before).length===2);
  check("complete toolchain correction",dlold.replace(dlpatch.before,dlpatch.after)===dlnew);
  const em=d.helper_corrections[1];check("complete retained-text predecessor",bm.get("emit_retained_text").full===em.before.trimEnd());check("complete retained-text successor",cb.find(r=>r.name==="emit_retained_text").full===em.after.trimEnd());
  check("retained-text sole namespace change",em.before.replaceAll("selected13-global96","clock-zero-std").replaceAll("P196_SELECTED13_GLOBAL96","P196_CLOCK_ZERO_STD")===em.after);
  check("new header full identity",C.slice(0,cb[0].start)===d.new_header);
  check("full new scope function",cb.find(r=>r.name==="validate_scope").full===d.new_scope_function.trimEnd());
  check("complete main predecessor",B.slice(bm.get("main").start)===d.main_before);
  check("complete main successor",C.slice(cb.find(r=>r.name==="main").start)===d.main_after);
  const mf=apply(d.main_before,d.main_operations,false),mr=apply(d.main_after,d.main_operations,true);
  check("nineteen main changes",d.main_operations.length===19);check("whole main forward",mf.text===d.main_after);check("whole main inverse",mr.text===d.main_before);
  for(const r of mf.rows)check("main forward exact context "+r.step,r.pass,{offset:r.offset,before_pin:H.pin(r.before),after_pin:H.pin(r.after)});
  for(const r of mr.rows)check("main inverse exact context "+r.step,r.pass,{offset:r.offset});
  const wf=apply(BW,wd.operations,false),wr=apply(W,wd.operations,true);
  check("thirty-five workflow changes",wd.operations.length===35);check("whole workflow forward",wf.text===W);check("whole workflow inverse",wr.text===BW);
  for(const r of wf.rows)check("workflow forward exact context "+r.step,r.pass,{offset:r.offset,before_pin:H.pin(r.before),after_pin:H.pin(r.after)});
  for(const r of wr.rows)check("workflow inverse exact context "+r.step,r.pass,{offset:r.offset});
  const region=s=>s.slice(s.indexOf("          controller_started=$(date +%s)\n"),s.indexOf("      - name: Preserve",s.indexOf("          controller_started=$(date +%s)\n")));
  const streamedOld=region(SW),streamedCurrent=region(W),streamedAdjusted=streamedOld.replaceAll("thirteen-103","clock-zero-std").replaceAll("selected13-global96","clock-zero-std").replaceAll("185m python3","65m python3").replaceAll('"wall_limit_minutes": 185','"wall_limit_minutes": 65');
  check("complete live-tee block only prefix and wall change",streamedAdjusted===streamedCurrent);
  const scope={subjects:2,original_research_dependencies:0,total_repository_modules:2,new_source_axiom_commands:7,old_source_compiles:0,old_proof_replays:0,original_actions_artifact_downloads:0,canonical_acceptance:false,ledger_adoption:false};
  check("fixed inventory scope",eq(inv.scope,scope));check("fixed config scope",eq(cfg.scope,scope));check("fixed handoff scope",eq(handoff.scope,scope));check("fixed index scope",eq(idx.scope,scope));
  check("inert config",cfg.ready===false);check("nonoperational inventory",inv.ready===false);
  check("no research objects or foundation",eq(inv.original_objects,[])&&inv.foundation_bundle===null);
  check("only externalStd",eq(inv.external,["Std"]));
  check("CP142 inventory/config",inv.source_checkpoint==="f535429ab458e07b61c7dd80430feaf4e4a74fb3"&&cfg.source_checkpoint===inv.source_checkpoint&&handoff.source_checkpoint.commit===inv.source_checkpoint&&idx.source_checkpoint===inv.source_checkpoint);
  const cp=JSON.parse(get("std2_checkpoint_metadata").text);check("exact CP142 tree and parent",cp.sha===inv.source_checkpoint&&cp.tree.sha===inv.source_checkpoint_tree&&cp.parents.length===1&&cp.parents[0].sha===inv.source_checkpoint_parent);
  const expectedSources=["d021fc42557be83baa30e86a0f374733c6bd4215","af73080ba372b2dc0d9941f8116ad6ead83b3e37"],expectedReviews=["f210304ab934520b7bf4cd22157237141930ced9","7935f22adc34188db8ddc9375a3c2804b2a87be0"];
  const subjects=[];
  for(const [i,r]of inv.subjects.entries()){
    const src=by.get(r.source.git_blob),review=by.get(r.source_review.git_blob);
    check("ordered subject pin "+i,r.source.git_blob===expectedSources[i]);check("ordered source review "+i,r.source_review.git_blob===expectedReviews[i]);
    check("complete source identity "+i,src&&eq(H.pin(src.text),r.source));check("full review identity "+i,review&&eq(H.pin(review.text),r.source_review));
    check("NOT_INVOKED subject "+i,r.prior_status==="NOT_INVOKED");check("source path "+i,r.stored_source==="source/"+r.module.replaceAll(".","/")+".lean.txt");
    const imports=[...src.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),commands=[...src.text.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
    check("actual Std-only imports "+i,eq(imports,["Std"])&&eq(r.imports,imports)&&eq(inv.imports[r.module],imports));
    const namespace=[...src.text.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(m=>m[1]).join("."); const qualifiedCommands=commands.map(n=>n.includes(".")?n:namespace+"."+n); check("complete source namespace "+i,namespace===r.module.replace(/^P196\./,"")); check("complete actual print order "+i,eq(qualifiedCommands,r.axiom_commands));check("committed source checkpoint "+i,r.committed_source.commit===inv.source_checkpoint&&r.committed_source.full_text_readback===true);
    check("source review full membership "+i,inv.source_reviews.some(x=>eq(x,r.source_review)));subjects.push({module:r.module,source:r.source,full_source:src.text,imports,commands,qualified_commands:qualifiedCommands,review:r.source_review,committed_source:r.committed_source});
  }
  check("two subject rows",subjects.length===2);check("seven print commands",subjects.reduce((a,r)=>a+r.commands.length,0)===7);check("two import nodes",Object.keys(inv.imports).length===2);
  check("source reviews preserved in config",eq(cfg.source_reviews,inv.source_reviews));check("subjects preserved in handoff",eq(handoff.subjects,inv.subjects));
  for(const [field,key]of [["controller","std2_controller"],["tests","std2_tests"],["restoration","std2_inventory"]])check("operative config pin "+field,eq(cfg[field],get(key).pin));
  check("workflow exact INPUTS digest",W.includes("P196_INPUTS_SHA256: "+get("std2_inputs").pin.sha256));
  check("only four pending config slots",cfg.source_stage_commit==="INVALID_PENDING_SOURCE_STAGE"&&cfg.source_stage_tree==="INVALID_PENDING_SOURCE_STAGE_TREE"&&cfg.controller_review.git_blob==="INVALID_PENDING_INDEPENDENT_EXECUTABLE_REVIEW"&&cfg.controller_comparison.git_blob==="INVALID_PENDING_INDEPENDENT_EXECUTABLE_COMPARISON");
  check("reserved branch",cfg.branch==="ci/494839-clock-zero-std-source-verification"&&W.includes("      - "+cfg.branch));
  check("exact workflow path",cfg.workflow===".github/workflows/p196_clock_zero_std_source_verification.yml"&&W.includes("/"+cfg.workflow));
  const lim={fixture_wall_seconds:120,fixture_address_space_bytes:2147483648,controller_wall_minutes:65,job_timeout_minutes:75,per_subject_wall_seconds:1200,per_subject_address_space_bytes:6442450944,per_subject_threads:1,per_subject_log_bytes:33554432,per_subject_file_bytes:67108864};
  check("all fixed resource limits",eq(cfg.limits,lim)&&eq(handoff.limits,lim));check("20case metadata",cfg.required_synthetic_tests===20&&handoff.required_synthetic_tests===20);
  const tc=cfg.toolchain;check("official fixed release identity",tc.repository==="leanprover/lean4"&&tc.tag==="v4.19.0"&&tc.asset_id===250981932&&tc.asset_bytes===343842845&&tc.asset_name==="lean-4.19.0-linux.tar.zst"&&tc.url==="https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst"&&tc.archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
  check("toolchain retained in handoff",eq(tc,handoff.toolchain));check("baseline controller provenance",eq(cfg.baseline_provenance.native3_controller,get("std2_baseline_controller").pin));check("complete baseline review provenance",eq(cfg.baseline_provenance.native3_full_peer,get("std2_baseline_peer").pin));
  const main=cb.find(r=>r.name==="main").full;
  check("exact one new-subject compile call site",(main.match(/process = run_process\(\[str\(lean\), "-j1", "-o", str\(object_path\), relative\.as_posix\(\)\]/g)||[]).length===1);
  check("research restoration helper calls removed",!/\b(?:restore_foundation|copy_original|prepare_shared_import_root|authenticate_reused_official|select_official_originals)\(/.test(C));
  check("source inventory preinvoke gate",main.indexOf("validate_scope(manifest)")>=0&&main.indexOf("validate_scope(manifest)")<main.indexOf("download_toolchain("));
  check("fixed source bytes before invoke",main.includes('verify_bytes(data, subject["source"], "selected source")')&&main.includes('verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")')&&main.includes('verify_bytes(source.read_bytes(), subject["source"], "post-invocation source")'));
  const raw=main.indexOf('"ORIGINAL.olean.bin"'),audit=main.indexOf("audit_axioms("),envelope=main.indexOf("original_envelope(");
  check("raw retained before audit/envelope",raw>=0&&raw<audit&&audit<envelope,{raw,audit,envelope});
  check("partial unaccepted bytes retained",main.includes("PARTIAL_UNACCEPTED.olean.bin"));
  check("interruption lower-bound accounting",main.includes("native_invocations_count_is_lower_bound")&&main.includes("started_without_final_process_record"));
  check("process receipt immediate",main.indexOf('"PROCESS.json", process')>main.indexOf("process = run_process(")&&main.indexOf('"PROCESS.json", process')<main.indexOf("audit_axioms("));
  const methods=[...T.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)[^\n]*/gm)],classEnd=T.indexOf("\ndef main():");
  const methodRecords=methods.map((m,i)=>{const end=i+1<methods.length?methods[i+1].index:classEnd;const full=T.slice(m.index,end).trimEnd();return {name:m[1],signature:m[0],signature_pin:H.pin(m[0]),full,full_pin:H.pin(full)};});
  const cases=methodRecords.filter(r=>/^test_\d\d_/.test(r.name));
  check("exact twenty unique numbered fixture cases",cases.length===20&&eq(cases.map(r=>r.name.slice(5,7)),Array.from({length:20},(_,i)=>String(i+1).padStart(2,"0"))));
  check("fixture no skipped expected failures",!/@unittest\.(skip|expectedFailure)|@skip|\bskipTest\(/.test(T));
  check("fixture controller exact full pin",T.includes(get("std2_controller").pin.git_blob)&&T.includes(get("std2_controller").pin.sha256)&&T.includes('"bytes": '+get("std2_controller").pin.bytes));
  check("fixture initial full file validation",T.includes('C.verify_bytes((GATE / "controller.py").read_bytes(), EXPECTED_CONTROLLER')&&T.includes('C.verify_bytes((GATE / "RESTORATION.json").read_bytes(), CFG["restoration"]')&&T.includes('"synthetic selected source"')&&T.includes('"synthetic independent source review"'));
  check("fixture context manager bounded mocks",T.includes("@contextmanager\ndef fake_run")&&T.includes('patch.object(C, "download_toolchain", side_effect=toolchain)')&&T.includes('patch.object(C, "run_process", side_effect=process)')&&T.includes('patch.object(C, "git_read", side_effect=git)'));
  check("fixture count before and after",T.includes("suite.countTestCases() != 20")&&T.includes("result.wasSuccessful() and result.testsRun == 20"));
  check("fixture report CLI matches workflow",T.includes('parser.add_argument("--report", required=True)')&&W.includes('--report "$RUNNER_TEMP/p196-clock-zero-std-source-fixtures/RESULT.json"'));
  check("fixture report fails on any error",T.includes('return 0 if report["status"] == "PASS" else 1'));
  const workflowChecks=[
    ["only contents read",W.includes("permissions:\n  contents: read\n")&&!/contents: write|actions: write|id-token:/.test(W)],
    ["push only no manual/PR trigger",W.includes('"on":\n  push:')&&!/workflow_dispatch|pull_request|workflow_run/.test(W)],
    ["concurrency preserved",W.includes("cancel-in-progress: false")],
    ["exact four workflow steps",(W.match(/^      - name:/gm)||[]).length===4],
    ["checkout pinned",W.includes("actions/checkout@"+cfg.actions.checkout)&&W.includes("ref: ${{ github.sha }}")&&W.includes("fetch-depth: 3")&&W.includes("persist-credentials: false")],
    ["upload pinned",W.includes("actions/upload-artifact@"+cfg.actions.upload_artifact)],
    ["hosted syntax before fixtures",W.indexOf("python3 -m py_compile")<W.indexOf("timeout --signal=TERM --kill-after=5s 120s")],
    ["hosted fixture memory and cores",W.includes("resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))")&&W.includes("resource.setrlimit(resource.RLIMIT_CORE, (0, 0))")],
    ["fixture failure gates subjects",W.includes('exit "$fixture_rc"')],
    ["live unbuffered tee",W.includes("65m python3 -u")&&W.includes('tee "$RUNNER_TEMP/p196-clock-zero-std-source-control/STDOUT.txt"')],
    ["immediate separate pipeline statuses",W.includes('controller_pipeline=("${PIPESTATUS[@]}")')&&W.includes('controller_rc="${controller_pipeline[0]}"')&&W.includes('stdout_tee_rc="${controller_pipeline[1]}"')],
    ["controller and tee failure preserved",W.includes('if [ "$controller_rc" -ne 0 ]; then exit "$controller_rc"; fi\n          exit "$stdout_tee_rc"')],
    ["no duplicate controller stdout cat",!W.includes('cat "$RUNNER_TEMP/p196-clock-zero-std-source-control/STDOUT.txt"')],
    ["fixed job timeout",W.includes("timeout-minutes: 75")],
    ["always full four output roots",W.includes("if: always()")&&W.includes("/p196-clock-zero-std-source-fixtures/")&&W.includes("/p196-clock-zero-std-source-control/")&&W.includes("/p196-clock-zero-std-source-evidence/")&&W.includes("/p196-clock-zero-std-source-work/new-lib/")],
    ["retention exact",W.includes("retention-days: 90")&&W.includes("compression-level: 0")&&W.includes("overwrite: false")],
    ["ready and first-run bootstrap",W.includes('cfg["ready"] is not True or os.environ["GITHUB_RUN_ATTEMPT"] != "1"')]
  ];for(const [n,p]of workflowChecks)check("workflow "+n,p);
  check("two independent complete CP142 source reads",input.committed_reads.length===2); for(const r of input.committed_reads) check("independent CP142 committed body "+r.module,r.complete_text_readback===true&&eq(r.actual,r.expected),r);
  return {schema:"p196-clock-zero-std-independent-executable-comparison-v1",status:failures.length?"FAIL_SOURCE_STATIC_CHECKS":"PASS_SOURCE_STATIC_CHECKS_NOT_EXECUTED",input_index:input.index.pin,input_handoff:input.handoff.pin,independent_committed_source_reads:input.committed_reads,checks,check_count:checks.length,failures,counts:{indexed_files:20,controller_blocks:22,unchanged_blocks:18,fixture_cases:20,fixture_methods:methodRecords.length,main_inverse_operations:19,workflow_inverse_operations:35,subjects:2,original_research_dependencies:0,prints:7},full_controller_blocks:bodyRecords,full_fixture_blocks:blocks(T).map(r=>({...r,full_pin:H.pin(r.full)})),full_fixture_methods:methodRecords,main_forward:mf.rows,main_inverse:mr.rows,workflow_forward:wf.rows,workflow_inverse:wr.rows,streamed_block:{prior:streamedOld,current:streamedCurrent,exact_prefix_wall_normalization:streamedAdjusted===streamedCurrent},subject_interfaces:subjects,current_inert_inputs:cfg,current_inventory:inv,current_workflow:W,execution:{Python_syntax:"NOT_RUN",fixtures:"NOT_RUN",controller:"NOT_RUN",Lean:"NOT_RUN",models:"NOT_RUN",original_payload_reads:0,original_actions_acquisitions:0,ref_actions:0},qualification:"Independent complete source reading plus text/metadata comparisons only. This utility does not parse or execute Python/YAML, compile Lean, validate theorem proofs, or activate a workflow."};
}