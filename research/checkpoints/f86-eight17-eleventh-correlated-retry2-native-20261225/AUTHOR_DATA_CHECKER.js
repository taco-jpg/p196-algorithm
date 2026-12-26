function verifyEleventhRetry2Data(I,H) {
  const checks=[];
  const check=(name,condition,details=null)=>checks.push({name,passed:condition===true,details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>H.textPin(s);
  const parse=p=>JSON.parse(I.current_bodies[p]===undefined?I.baseline_complete_bodies[p]:I.current_bodies[p]);
  const B=Object.fromEntries(I.baseline_records.map(r=>[r.path,r]));
  const paths=new Set(I.planned_paths);
  check("baseline count1264",I.baseline_records.length===1264);
  check("current planned count1330",paths.size===1330&&I.planned_paths.length===1330);
  check("all paths canonical",I.planned_paths.every(p=>p&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").includes("..")));
  check("no active workflow paths",I.planned_paths.every(p=>!p.startsWith(".github/")));
  for(const r of I.baseline_records){
    check("baseline regular mode:"+r.path,r.mode==="100644");
    check("baseline hashes:"+r.path,/^[a-f0-9]{64}$/.test(r.sha256)&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1));
    check("baseline size:"+r.path,Number.isInteger(r.bytes)&&r.bytes>=0);
    const keep=I.preservation_rows.find(x=>x.path===r.path);
    check("exact preservation record:"+r.path,!!keep&&keep.sha256===r.sha256&&keep.git_blob_sha1===r.git_blob_sha1&&keep.bytes===r.bytes&&keep.mode===r.mode);
    check("preserved path exists:"+r.path,!!keep&&paths.has(keep.preserved_at));
    check("correct unchanged/archive mapping:"+r.path,!!keep&&keep.preserved_at===(I.changed_paths.includes(r.path)?"prior/retry1_activation_d45/"+r.path:r.path));
  }
  for(const [p,s] of Object.entries(I.baseline_complete_bodies)){
    const r=B[p],q=pin(s);
    check("retained complete baseline body:"+p,!!r&&q.sha256===r.sha256&&q.bytes===r.bytes&&q.git_blob_sha1===r.git_blob_sha1);
  }
  check("modified20 exact",I.changed_paths.length===20&&new Set(I.changed_paths).size===20);
  check("archive20 exact",I.archived_rows.length===20);
  check("added66 exact",I.planned_paths.filter(p=>!B[p]).length===66);
  check("all original42 rows exact",I.baseline_records.filter(r=>r.path.startsWith("original42/")).length===1021&&I.changed_paths.every(p=>!p.startsWith("original42/")));
  const C=I.current_bodies["run_gate.py"],W=I.current_bodies["WORKFLOW.yml"],oldC=I.baseline_complete_bodies["run_gate.py"],oldW=I.baseline_complete_bodies["WORKFLOW.yml"];
  for(const [label,current,original,p] of [["controller",C,oldC,"CONTROLLER_DELTA.json"],["workflow",W,oldW,"WORKFLOW_DELTA.json"]]){
    const d=parse(p);let forward=original;
    check(label+" original whole binding",eq(pin(original),d.baseline));
    check(label+" current whole binding",eq(pin(current),d.current));
    check(label+" group count",d.groups===d.substitutions.length&&d.groups===(label==="controller"?11:2));
    for(const s of d.substitutions){
      check(label+" old occurrence:"+s.id,forward.split(s.old).length-1===s.count);
      check(label+" before hash:"+s.id,pin(forward).sha256===s.before_sha256);
      forward=forward.split(s.old).join(s.new);
      check(label+" after hash:"+s.id,pin(forward).sha256===s.after_sha256);
    }
    check(label+" whole forward",forward===current);
    let inverse=current;
    for(const s of [...d.substitutions].reverse()){
      check(label+" new occurrence inverse:"+s.id,inverse.split(s.new).length-1===s.count);
      inverse=inverse.split(s.new).join(s.old);
    }
    check(label+" whole inverse",inverse===original);
  }
  const suffixStart="def bind_restored(",mainStart="def main():",stageStart="        def stage(",stageEnd='        need(len(record["targets"])';
  const suffix=C.slice(C.indexOf(suffixStart)),oldSuffix=oldC.slice(oldC.indexOf(suffixStart));
  const main=C.slice(C.indexOf(mainStart)),oldMain=oldC.slice(oldC.indexOf(mainStart));
  const stage=C.slice(C.indexOf(stageStart),C.indexOf(stageEnd,C.indexOf(stageStart)));
  check("whole bind/main exact",suffix===oldSuffix&&pin(suffix).bytes===15986&&pin(suffix).sha256==="47775b268f437c2a4b1620991f7bc1948431988d5dc7f054bece0fc85a839a4f");
  check("whole main exact",main===oldMain&&pin(main).bytes===12191);
  check("native3921 exact",stage===I.native_stage&&pin(stage).bytes===3921&&pin(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  const prePrefix=oldC.slice(oldC.indexOf("def preflight("),oldC.indexOf('    need(pins["source_authorities"]'));
  check("base preflight controls unchanged",C.includes(prePrefix));
  check("helpers not modified",["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].every(p=>!I.changed_paths.includes(p)));
  check("schema literal fixed",C.includes('SCHEMA = "p196-r64-eight17-eleventh-native-v1"')||C.includes("SCHEMA = 'p196-r64-eight17-eleventh-native-v1'"));
  check("workflow schema exact",W.includes("p196-r64-eight17-eleventh-native-v1")&&!W.includes("eleventh-eleventh"));
  check("fresh route controller",C.includes("BRANCH = '"+I.branch+"'"));
  check("fresh workflow route7",W.split("f86-eight17-eleventh-correlated-retry2-native").length-1===7);
  check("no retry1 route current workflow",!W.includes("f86-eight17-eleventh-correlated-retry1-native"));
  check("workflow outer90",/timeout-minutes:\s*90/.test(W));
  check("workflow source projection exact",W.includes('"bytes":32024,"sha256":"47864e415e128a6c41086f6c5785e248bb50a9e131e0046924e5174f3fa93c53"'));
  const R=parse("source_repair2_review/INDEPENDENT_SOURCE_REVIEW.json"),RB=parse("source_repair2_review/INDEPENDENT_BINDINGS.json"),RC=parse("source_repair2_review/INDEPENDENT_DATA_CHECKS.json"),E=parse("ENDPOINTS.json").endpoints[0],T=parse("TARGET_SPEC.json").targets[0];
  check("genuine review hash",pin(I.current_bodies["source_repair2_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="2401b6807256355be5374de71fe9268d6be482a7bcbbe6705554ea43ac97df86");
  check("genuine review status/schema",R.schema===1&&R.status==="PASS_UNCOMPILED"&&R.review_kind==="INDEPENDENT_ELEVENTH43_EXPLICIT_UNFOLD_REPAIR2_SOURCE_REVIEW");
  check("genuine candidate",R.candidate.commit===R.candidate_commit&&R.candidate_commit==="0b816d22ee340d058893ebca53d414bed324bb87"&&R.candidate.sole_parent==="5b3c2f7424cdb89b29cdf75cf77c613dcaf244b2");
  check("source reviewer not author",R.reviewer.current_source_author===false&&R.reviewer.current_candidate_editor===false&&I.roles.current_source_author==="/root"&&I.roles.current_source_reviewer==="/root/audit_existing"&&I.roles.current_controls_author==="/root/audit_existing"&&I.roles.current_controls_independent_reviewer==="/root");
  check("no source-only approval misuse",R.approval_limits.source_review_only===true&&R.approval_limits.control_review===false&&R.approval_limits.native_activation===false);
  check("492 review checks",R.independent_data_checks.count===492&&R.independent_data_checks.all_passed===true&&RC.count===492&&RC.passed===492&&RC.failed.length===0&&RC.all_checks.length===492&&RC.all_checks.every(r=>r.passed===true));
  check("complete review bindings",eq(R.candidate,RB.candidate)&&RB.all_current_files.length===15);
  for(const r of RB.all_current_files){
    const p="source_repair2/"+r.path,s=I.current_bodies[p],q=pin(s);
    check("current15 complete:"+r.path,q.sha256===r.sha256&&q.bytes===r.bytes&&q.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644"&&r.actual_mode==="100644");
  }
  check("original17/14/five/33",R.original_binders===17&&R.original_premises===14&&R.new_premises===0&&R.conclusion_implications===5&&R.literal_quadruples===33&&E.original_binders===17&&E.original_premises===14);
  check("complete source type",R.full_type===R.complete_source_type&&R.full_type===E.full_declaration);
  check("complete literal type",R.full_literal_type===R.complete_literal_audit_type&&R.full_literal_type===E.audit_literal_type);
  check("telescope and support",R.public_telescope===E.public_telescope&&eq(R.literal_support,E.literal_support));
  check("endpoint unchanged",R.endpoint===E.endpoint&&T.endpoints.length===1&&T.endpoints[0]===E.endpoint);
  const source=I.current_bodies[T.source_file],audit=I.current_bodies["source_repair2/draft/FullTypeAudit.lean.txt"],r1=I.current_bodies["source_repair2/original/FailedR1.lean.txt"],d=parse("source_repair2/EXACT_SOURCE_DELTA.json");
  check("selected source exact",source===I.current_bodies["source_repair2/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"]&&pin(source).sha256===T.source_sha256&&T.source_sha256===R.source.sha256&&pin(source).bytes===32024);
  check("audit unchanged",pin(audit).sha256===T.audit_sha256&&T.audit_sha256===R.audit.sha256&&R.full_audit_text===audit&&pin(audit).bytes===2476&&B[T.audit_file].sha256===T.audit_sha256&&!I.changed_paths.includes(T.audit_file));
  check("three source spans",d.spans.length===3&&d.byte_difference===-63&&d.original.sha256===pin(r1).sha256&&d.repaired.sha256===pin(source).sha256);
  let forward=r1;for(const s of d.spans){check("sequential source old:"+s.character_offset,forward.slice(s.character_offset,s.character_offset+s.old.length)===s.old);forward=forward.slice(0,s.character_offset)+s.new+forward.slice(s.character_offset+s.old.length);}
  let inverse=source;for(const s of [...d.spans].reverse()){check("sequential source new:"+s.character_offset,inverse.slice(s.character_offset,s.character_offset+s.new.length)===s.new);inverse=inverse.slice(0,s.character_offset)+s.old+inverse.slice(s.character_offset+s.new.length);}
  check("whole source forward/inverse",forward===source&&inverse===r1);
  check("source preserves headers/model/limits",R.preservation.complete_headers===48&&R.preservation.structure_headers_included===2&&R.preservation.finite_model_and_eight_row_certificates_exact===true&&R.preservation.model_or_certificate_reevaluation===false&&R.preservation.imports_and_options_exact===true&&R.preservation.maxRecDepth===1024&&R.preservation.maxHeartbeats===8000000);
  for(const row of I.copy_lineages){const s=I.current_bodies[row.path],q=pin(s);check("complete copied lineage:"+row.path,q.sha256===row.sha256&&q.git_blob_sha1===row.git_blob_sha1&&q.bytes===row.bytes&&row.mode==="100644");}
  const M=parse("accepted_imports.json"),X=parse("EXACT_SOURCE_CLOSURE.json");
  check("accepted43 manifest untouched",pin(I.baseline_complete_bodies["accepted_imports.json"]).sha256===R.preservation.accepted43_manifest.sha256&&!I.changed_paths.includes("accepted_imports.json")&&M.imports.length===43);
  check("accepted root has no pending",M.pending_roots.length===0&&X.accepted_inputs===43&&X.pending_inputs===0&&X.total_nodes===44&&X.project_edges===80&&X.standard_edges===5&&X.new_modules===1);
  check("all43 input rows retained",I.pins_draft.closure.sha256===B["accepted_imports.json"].sha256&&I.pins_draft.closure.expected_import_count===43);
  check("entire runtime unchanged",eq(I.pins_draft.runtime,I.baseline_pins.runtime)&&I.pins_draft.runtime.actual_runtime_entry_count===5151&&!I.changed_paths.includes("runtime_manifest.json"));
  check("runtime historical records",I.pins_draft.runtime.inventory_entry_count===5145&&I.pins_draft.runtime.inventory_regular_file_count===4672&&I.pins_draft.runtime.hydrator_parent_count===6);
  check("scope unchanged",eq(I.pins_draft.new_scope,I.baseline_pins.new_scope)&&eq(I.pins_draft.new_scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3}));
  check("limits unchanged",eq(I.pins_draft.limits,I.baseline_pins.limits)&&eq(I.pins_draft.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  check("fence historical snapshot unchanged",I.pins_draft.native_task_fence===1&&!I.changed_paths.includes("ACTUAL_NATIVE_CLAIM.json")&&parse("ACTUAL_NATIVE_CLAIM.json").task.fence===1);
  check("disabled current",I.pins_draft.enabled===false&&I.pins_draft.activation_blockers.length===3);
  check("pending control review honest",parse("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_SOURCE_CONTROL_REVIEW"&&parse("INDEPENDENT_CONTROL_REVIEW.json").control_approval===null);
  check("two-field review descriptor",eq(Object.keys(I.pins_draft.control_review).sort(),["file","sha256"])&&I.pins_draft.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&I.pins_draft.control_review.sha256===pin(I.current_bodies["INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
  const req=parse("CONTROL_REVIEW_REQUIREMENTS.json");
  check("required genuine control status",req.required_status==="PASS_EIGHT17_ELEVENTH43_SOURCE_CONTROL_REVIEW_INACTIVE");
  check("required map count",req.packet_file_count===1330&&req.approved_immutable_input_count===1328);
  check("required four code hashes",Object.keys(req.approved_code_sha256).length===4&&req.approved_code_sha256["run_gate.py"]===pin(C).sha256);
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"])check("required helper exact:"+p,req.approved_code_sha256[p]===B[p].sha256);
  check("required workflow hash",req.approved_workflow_sha256===pin(W).sha256);
  check("source authority exact",eq(I.pins_draft.source_authorities,parse("TARGET_SPEC.json").source_authorities)&&eq(I.pins_draft.source_authorities,req.genuine_source_authorities));
  const cfg=parse("CONFIG_DELTA.json");check("config8 groups",cfg.non_file_change_count===8&&cfg.changes.length===8);
  let cfgForward=JSON.parse(JSON.stringify(cfg.before_non_files));for(const r of cfg.changes)cfgForward[r.field]=r.new;
  let cfgInverse=JSON.parse(JSON.stringify(cfg.after_non_files));for(const r of [...cfg.changes].reverse())cfgInverse[r.field]=r.old;
  check("config whole forward",eq(cfgForward,cfg.after_non_files));check("config whole inverse",eq(cfgInverse,cfg.before_non_files));
  const oldRestored={};for(const key of cfg.original_key_order)oldRestored[key]=key==="files"?I.baseline_pins.files:cfgInverse[key];
  check("old pins exact inverse",JSON.stringify(oldRestored,null,2)+"\n"===I.baseline_complete_bodies["gate_pins.json"]);
  const failed=parse("original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/run.json"),capture=parse("original_r1_failure/ORIGINAL_FAILURE_CAPTURE.json");
  check("failure exact run/head",capture.run_id===51908317653&&capture.job_id===160487508690&&capture.head===I.baseline_head&&failed.source_commit===I.baseline_head);
  check("only failed compile",failed.status==="failed"&&failed.targets.length===0&&failed.stages.length===1&&failed.stages[0].stage==="compile"&&failed.stages[0].returncode===1);
  check("old43/runtime after failure",failed.stages[0].postcheck.status==="passed"&&failed.stages[0].postcheck.accepted_import_count===43&&failed.stages[0].postcheck.runtime.actual_entries===5151);
  check("actual failure source copies",I.current_bodies["source_repair2/original_failure/run.json"]===I.current_bodies["original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/run.json"]&&I.current_bodies["source_repair2/original_failure/ORIGINAL_FAILURE_CAPTURE.json"]===I.current_bodies["original_r1_failure/ORIGINAL_FAILURE_CAPTURE.json"]);
  check("original failed compile log exact",pin(I.current_bodies["original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/OuterElevenTenEightSeventeenEleventhSupport.compile.log"]).sha256===R.native_evidence.original_compile_log.sha256);
  check("no failed theorem acceptance",R.native_evidence.failed_recovery_sorryAx_rejected===true&&R.native_evidence.repaired_source_compiled===false&&R.native_evidence.repaired_source_officially_replayed===false&&R.native_evidence.repaired_literal_audit_executed===false&&R.native_evidence.repaired_axioms===null);
  check("source guard retains R1 authority",C.includes("R1_SOURCE_AUTHORITIES =")&&C.includes('current_authority = R1_SOURCE_AUTHORITIES[target["module"]]')&&C.includes("forward, inverse = original_text, r1_source_text"));
  check("source guard uses explicit current bindings",C.includes('repair2_checks["count"] == repair2_checks["passed"] == 492')&&C.includes('for row in repair2_bindings["all_current_files"]')&&C.includes('for span in reversed(repair2_delta["spans"])'));
  check("no project/provider/ref actions",Object.values(I.author_actions).every(x=>x===0));
  const failedChecks=checks.filter(r=>!r.passed);
  return {schema:1,status:failedChecks.length?"FAIL":"PASS_AUTHOR_DATA_ONLY",kind:"Pure JavaScript DATA bytes/schema/inverse checks; not project code, a proof, a controller invocation or independent approval",count:checks.length,passed:checks.length-failedChecks.length,failed:failedChecks,all_checks:checks,scope:{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3},full_current_maps:"Finalized after this acyclic author report; verified again in the external full readback receipt.",author_actions:I.author_actions};
}
