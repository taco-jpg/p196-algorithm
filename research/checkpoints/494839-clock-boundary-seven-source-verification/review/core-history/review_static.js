function native7CoreReview(I,H){
 const checks=[]; const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 function replaceWhole(text,ops,reverse,label){
   const steps=reverse?[...ops].reverse():ops;
   for(let i=0;i<steps.length;i++){
     const op=steps[i],a=reverse?op.after:op.before,b=reverse?op.before:op.after;
     if(a===""){check(label+"/"+i+"/empty-anchor",false);throw Error("Empty inverse anchor");}
     const count=text.split(a).length-1;
     const expected=op.count??1;
     check(label+"/"+i+"/occurrences",count===expected,{label:op.label,actual:count,expected});
     text=text.split(a).join(b);
   }return text;
 }
 const bd=I.delta.value,td=I.templateDelta.value;
 const projected=replaceWhole(I.baseline.text,bd.projection_changes,false,"projection");
 check("projection/exact-embedded-source",projected===I.history.value.source);
 check("projection/complete-pin",same(H.pin(projected),bd.projection_source));
 const integrated=replaceWhole(projected,bd.authentication_integration,false,"integration");
 check("integration/exact-current",integrated===I.current.text);
 // The removed fail-closed line has an empty after. Reinsert it by its retained adjacent anchor.
 let undone=I.current.text;
 for(const op of [...bd.authentication_integration].reverse()){
   if(op.after!==""){
     const n=undone.split(op.after).length-1;
     check("integration-inverse/"+op.label,n===1);undone=undone.replace(op.after,op.before);
   }else{
     const anchor='        restored_modules = validate_scope(manifest)\n';
     check("integration-inverse/deleted-draft-anchor",undone.split(anchor).length-1===1);
     undone=undone.replace(anchor,op.before+anchor);
   }
 }
 check("integration/whole-inverse",undone===projected);
 const original=replaceWhole(undone,bd.projection_changes,true,"projection-inverse");
 check("projection/whole-inverse",original===I.baseline.text);
 function blocks(text){
   const starts=[...text.matchAll(/^(?:async )?def\s+([A-Za-z_]\w*)\s*\(|^class\s+([A-Za-z_]\w*)\b/gm)];
   return starts.map((m,i)=>{const full=text.slice(m.index,starts[i+1]?.index??text.length);
     const first=full.indexOf(":\n");return{name:m[1]||m[2],signature:full.slice(0,first+1),full};});
 }
 const old=blocks(I.baseline.text),cur=blocks(I.current.text),by=new Map(cur.map(x=>[x.name,x]));
 const changed=[],unchanged=[],records=[];
 for(const b of old){
   const n=by.get(b.name);check("function/"+b.name+"/retained",!!n);
   check("function/"+b.name+"/signature",n?.signature===b.signature);
   if(n?.full===b.full) unchanged.push(b.name);else changed.push(b.name);
   records.push({name:b.name,signature:b.signature,old_full:b.full,current_full:n?.full,old_pin:H.pin(b.full),current_pin:n?H.pin(n.full):null,whole_body_equal:n?.full===b.full});
 }
 check("functions/33-old-34-current",old.length===33+0&&cur.length===34);
 check("functions/28-exact",unchanged.length===28);
 check("functions/exact-five-changed",same(changed,["validate_scope","select_official_originals","restore_foundation","emit_retained_text","main"]));
 check("functions/single-new",same(cur.filter(x=>!old.some(y=>y.name===x.name)).map(x=>x.name),["authenticate_std2_original"]));

 let cfg=JSON.parse(JSON.stringify(I.configBaseline.value));
 for(const op of td.config_operations){
   check("config-forward/"+op.key+"/preimage",op.existed?Object.hasOwn(cfg,op.key)&&same(cfg[op.key],op.before):!Object.hasOwn(cfg,op.key));
   cfg[op.key]=op.after;
 }
 check("config/whole-forward",same(cfg,I.config.value));
 for(const op of [...td.config_operations].reverse()){
   check("config-inverse/"+op.key+"/image",same(cfg[op.key],op.after));
   if(op.existed)cfg[op.key]=op.before;else delete cfg[op.key];
 }
 check("config/whole-inverse",same(cfg,I.configBaseline.value));
 check("config/30-operations",td.config_operations.length===30);
 const wf=replaceWhole(I.workflowBaseline.text,td.workflow_operations,false,"workflow");
 check("workflow/whole-forward",wf===I.workflow.text);
 const ow=replaceWhole(I.workflow.text,td.workflow_operations,true,"workflow-inverse");
 check("workflow/whole-inverse",ow===I.workflowBaseline.text);
 check("workflow/9-operations",td.workflow_operations.length===9);
 const c=I.config.value,m=I.manifest.value;
 check("binding/controller",same(c.controller,I.current.pin));
 check("binding/restoration",same(c.restoration,I.manifest.pin));
 check("binding/authentication-basis",same(c.official_success_authentication_basis,I.basis.pin));
 check("binding/scope",same(c.scope,m.scope));
 check("binding/36-cases",c.required_synthetic_tests===36&&m.stage_needs.required_synthetic_cases===36);
 check("binding/CP145",c.source_checkpoint==="899766f405d1ceacab0b12a82d8a7e372e4e6595"&&c.source_checkpoint===m.source_checkpoint);
 check("binding/inert",c.ready===false&&c.source_stage_commit.startsWith("PENDING")&&c.source_stage_tree.startsWith("PENDING"));
 check("binding/review-slots-pending",c.controller_review.bytes===-1&&c.controller_comparison.bytes===-1);
 check("binding/fixture-slot-pending",c.tests.bytes===-1);
 check("binding/config-digest",I.workflow.text.includes("P196_INPUTS_SHA256: "+I.config.pin.sha256));
 const sourceSubjects=[...I.current.text.slice(I.current.text.indexOf("SUBJECTS = ("),I.current.text.indexOf("PREVIOUS_SOURCE_PINS")).matchAll(/\("([^"]+)", "([0-9a-f]{40})"\)/g)].map(x=>[x[1],x[2]]);
 check("binding/seven-exact-sources",same(sourceSubjects,m.subjects.map(x=>[x.module,x.source.git_blob]))&&sourceSubjects.length===7);
 check("binding/16-print-commands",m.subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===16);
 check("binding/not-invoked",m.subjects.every(s=>s.prior_status==="NOT_INVOKED"));
 check("binding/flat-reviews",m.source_reviews.length===12&&m.source_reviews.every(r=>typeof r.git_blob==="string"&&Number.isInteger(r.bytes)&&typeof r.sha256==="string"));
 check("binding/no-historical-original-selected",same(m.selected_official_modules,[])&&same(c.selected_official_modules,[])&&I.current.text.includes("SELECTED_OFFICIAL_MODULES = ()"));
 check("binding/unchanged-history",same(m.prior_official,I.basis.value.prior_official));
 const std="P196.W20ScalarT240.ClockZeroThreeRowCellFinite";
 check("binding/single-std2",same(m.selected_std2_modules,[std])&&same(c.selected_std2_modules,[std]));
 check("binding/37-50-87",m.original_objects.length===37&&m.foundation_bundle.selected.length===50&&new Set([...m.original_objects,...m.foundation_bundle.selected].map(r=>r.module)).size===87);
 const named=I.current.text.match(/STD2_METADATA_PINS = (\{[\s\S]*?\n\})\n\nREUSED_OFFICIAL_OBJECTS/);
 const metadataPins=named?JSON.parse(named[1]):null;
 check("binding/six-metadata-constants",same(metadataPins,c.std2_authentication_metadata)&&Object.keys(metadataPins||{}).length===6);
 Object.entries(c.std2_authentication_metadata).forEach(([name,pin])=>check("binding/std2/"+name,same(I.std2[name]?.pin,pin)&&same(H.pin(I.std2[name]?.text??""),pin)));
 check("limits/config-complete-old",same(c.limits,I.configBaseline.value.limits));
 check("limits/manifest-exact",m.limits.per_subject_wall_seconds===1200&&m.limits.per_subject_address_space_bytes===6442450944&&m.limits.per_subject_log_bytes===33554432&&m.limits.per_subject_file_bytes===67108864);

 const api=I.std2["STD2_CONSUMER_API.json"].value,prior=api.prior_std2_verification;
 const result=I.std2["STD2_RESULT.json"].value,auth=I.std2["STD2_AUTHENTICATION.json"].value;
 const retention=I.std2["STD2_RETENTION.json"].value,review=I.std2["STD2_ROOT_REVIEW.json"].value,pub=I.std2["STD2_PUBLICATION.json"].value;
 const custody=prior.custody;
 check("std2/manifest-exact-descriptor",same(m.prior_std2_verification,prior));
 check("std2/sole-appended-row",same(m.original_objects.filter(x=>x.module===std),[api.appended_original_object]));
 check("std2/original-run",prior.run_id===51963935036&&prior.run_attempt===1&&prior.job_id===160663261280&&prior.head_sha==="faf98bfcf1a09a63f05a9e70a5a0196ebb468cbc");
 check("std2/mandatory-raw-gate",prior.raw_decode_required_before_reuse===true&&prior.raw_decode_completed===false&&prior.new_compile_requested===false&&prior.proof_replay_requested===false);
 check("std2/custody-commit",custody.commit==="4db57b6240f01fe85b3281374e5152230eaf345e"&&custody.tree==="f930d903a9d75563b8935129078edc8259b9adff"&&custody.sole_parent===prior.head_sha);
 check("std2/original-result-status",result.schema==="p196-clock-zero-std-source-verification-result-v1"&&result.status==="TWO_NEW_CLOCK_ZERO_STD_SOURCE_OFFICIAL_VERIFICATION_PASS");
 check("std2/two-processes",result.official_subjects===2&&result.native_invocations===2&&result.completed_process_records===2&&result.native_invocations_count_is_lower_bound===false&&same(result.started_without_final_process_record,[]));
 check("std2/result-no-replay",result.old_source_compiles===0&&result.old_proof_replays===0&&result.old_kernel_object_keys_recomputed===0&&result.canonical_acceptance===false&&result.ledger_changed===false);
 check("std2/authentication-status",auth.schema==="p196-clock-zero-std-original-outcome-authentication-v1"&&auth.status==="TWO_ORIGINAL_NATIVE_PASSES_AND_ALL_RETAINED_TEXT_AUTHENTICATED_RAW_DECODE_PENDING"&&auth.passed===46&&auth.failed===0);
 check("std2/retention-status",retention.schema==="p196-clock-zero-std-original-inline-custody-v1"&&retention.status==="TWO_ORIGINAL_NATIVE_PASSES_RETAINED_RAW_DECODE_PENDING"&&retention.files.length===35&&retention.counts.owned_files_including_this_manifest===36);
 for(const [name,data] of [["auth",auth],["retention",retention]]){
  for(const key of ["run_id","run_attempt","job_id","head_sha"])check("std2/"+name+"/"+key,data[key]===prior[key]);
  check("std2/"+name+"/original-result",same(data.original_result,prior.result));
 }
 check("std2/root-review-status",review.schema==="P196.std2-original-custody-independent-root-review.v1"&&review.status==="PASS_EXACT_CUSTODY_SAFE_TO_PUBLISH_NO_RAW_REUSE"&&review.passed===96&&review.failed===0);
 check("std2/publication-status",pub.schema==="p196-clock-zero-std-original-custody-publication-v1"&&pub.status==="PUBLISHED_EXACT_RESEARCH_EVIDENCE_REFERENCE"&&pub.one_create_attempt===true&&pub.create_tool_error===false);
 for(const [name,data] of [["review",review.candidate],["publication",pub]]){
  for(const key of ["commit","tree","sole_parent","reference"])check("std2/"+name+"/"+key,data[key]===custody[key]);
  check("std2/"+name+"/exact-boundary",data.owned_prefix===custody.prefix&&data.owned_files===36&&data.added===36&&data.modified===0&&data.deleted===0&&data.outside_changes===0);
 }
 check("std2/publication-reference",pub.final_reference_readback.ref==="refs/heads/"+custody.reference&&pub.final_reference_readback.object.type==="commit"&&pub.final_reference_readback.object.sha===custody.commit);
 check("std2/historical-raw-pending",pub.raw_gzip_decodes===0&&pub.raw_installs===0&&review.raw_gzip_decodes===0&&review.raw_installs===0);
 const modules=["P196.W20ScalarT240.ClockZeroTwoRowSuffixFinite",std];
 check("std2/complete-two-success-order",same(prior.original_successes.map(x=>x.module),modules)&&same(result.subjects.map(x=>x.module),modules)&&same(result.successful_subjects,[...modules].sort())&&same(result.verified_subjects,[...modules].sort()));
 prior.original_successes.forEach((expected,i)=>{
   const row=result.subjects[i];
   check("std2/success/"+i+"/complete-source-object-cost-axioms",row.module===expected.module&&row.status===expected.status&&row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&same(row.source,expected.source)&&same(row.object,expected.original_object)&&same(row.retained_original_object,expected.original_object)&&same(row.execution,expected.execution)&&same(row.axioms,expected.axioms));
   check("std2/success/"+i+"/process",row.execution.returncode===0&&row.execution.termination===null&&row.execution.wall_limit_seconds===1200&&row.execution.address_space_limit_bytes===6442450944);
   for(const key of ["module","source","status","original_object","original_envelope","compressed_gzip","execution","axioms","raw_bounded_decode","raw_object_installed"])
    check("std2/success/"+i+"/retained-"+key,same(auth.objects[i][key],expected[key])&&same(retention.objects[i][key],expected[key]));
   for(const [key,payload] of [["committed_gzip","compressed_gzip"],["committed_envelope","original_envelope"]]){
    const x=expected[key];check("std2/success/"+i+"/"+key,x.ref===custody.commit&&x.path===custody.prefix+"/"+retention.objects[i].paths[payload]&&same({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256},expected[payload]));
   }
 });
 const selected=api.appended_original_object,succ=prior.original_successes[1];
 check("std2/selected-complete-costs",same(selected.source,succ.source)&&same(selected.object,succ.original_object)&&same(selected.original_execution,succ.execution)&&same(selected.printed_axioms,succ.axioms));
 check("std2/gzip-exact",selected.transport.kind==="gzip"&&same(selected.transport.pin,succ.compressed_gzip)&&selected.transport.retained_commit===custody.commit&&selected.transport.retained_path===succ.committed_gzip.path);
 check("std2/selected-pending",selected.bounded_gzip_and_raw_verification_required===true&&selected.raw_bounded_decode==="PENDING_BEFORE_INSTALLATION_OR_REUSE"&&selected.raw_object_installed===false&&selected.new_compile_requested===false&&selected.proof_replay_requested===false);
 check("std2/selected-four-empty-audits",succ.axioms.length===4&&succ.axioms.every(x=>x.axioms.length===0));
 check("std2/no-two-row-object",![...m.original_objects,...m.foundation_bundle.selected].some(x=>x.module===modules[0]));

 const main=by.get("main").full,activation=by.get("validate_activation").full,w=I.workflow.text;
 const ordered=(text,terms)=>{let at=-1;for(const term of terms){const next=text.indexOf(term,at+1);if(next<0)return false;at=next;}return true;};
 const patterns=[
 ["strict-std2-source-pins",'for filename, expected in STD2_METADATA_PINS.items():\n            std2_raw = (gate / filename).read_bytes()\n            verify_bytes(std2_raw, expected, "original Std2 metadata " + filename)'],
 ["exact-seven-output-paths",'prerequisites = subject_names.intersection(manifest["imports"][module])'],
 ["failed-prerequisite-block",'row.update(status="BLOCKED_BY_FAILED_SUBJECT"'],
 ["first-invocation-only",'require(not (new_library / module_file(module, ".olean")).exists(), "subject object already exists")'],
 ["source-before",'verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")'],
 ["source-after",'verify_bytes(source.read_bytes(), subject["source"], "post-invocation source")'],
 ["fixed-lean-argv",'run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()]'],
 ["fixed-lean-limits",'1200, 6442450944, 67108864, 33554432)'],
 ["process-receipt-immediate",'row["execution"] = process\n            atomic_json(directory / "PROCESS.json", process)'],
 ["original-retained-before-audit",'retained_object = directory / "ORIGINAL.olean.bin"'],
 ["failed-object-custody",'shutil.copyfile(object_path, directory / "PARTIAL_UNACCEPTED.olean.bin")'],
 ["token-removed",'env.pop("GH_TOKEN", None)\n        env.pop("GITHUB_TOKEN", None)'],
 ["one-import-root",'env["LEAN_PATH"] = str(import_library)'],
 ["exact-std2-install-count",'require([r["module"] for r in installed_std2] == [STD2_MODULE]'],
 ["restored-prior-count-zero",'result["restored_prior_official_success_count"] = 0'],
 ["restored-std2-count-one",'result["restored_std2_success_count"] = 1'],
 ["flat-review-consumer",'for review in manifest["source_reviews"]:\n            data = git_blob(review, token)']
 ];
 patterns.forEach(([name,p])=>check("main-source/"+name,main.includes(p)));
 check("main-source/auth-before-restoration",ordered(main,["authenticate_std2_original(manifest, std2_metadata)","restore_foundation(","decode_object(","copy_original(","STD2_ORIGINAL_INSTALLATION.json","prepare_shared_import_root(","run_process("]));
 check("main-source/retain-before-audit",ordered(main,["retained_object = directory / \"ORIGINAL.olean.bin\"","shutil.copyfile(object_path, retained_object)","require(pin_file(retained_object) == row[\"object\"]","audit_axioms("]));
 check("main-source/no-incomplete-guard",!main.includes("INCOMPLETE DRAFT"));
 check("workflow/four-steps",[...w.matchAll(/^      - name:/gm)].length===4);
 check("workflow/exact-push-branch",w.includes('  push:\n    branches:\n      - '+c.branch));
 check("workflow/read-only-permission",w.includes("permissions:\n  contents: read"));
 check("workflow/attempt-one-bootstrap",w.includes('cfg["ready"] is not True or os.environ["GITHUB_RUN_ATTEMPT"] != "1"'));
 check("workflow/36-gate",w.includes('cfg["required_synthetic_tests"] != 36')&&w.includes("run 36 synthetic controller cases"));
 check("workflow/fixture-120s-2GiB",w.includes('timeout --signal=TERM --kill-after=5s 120s python3')&&w.includes("resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))"));
 check("workflow/controller-185m-unbuffered",w.includes('timeout --signal=TERM --kill-after=15s 185m python3 -u'));
 check("workflow/job-200m",w.includes("timeout-minutes: 200"));
 check("workflow/pipeline-statuses",w.includes('controller_pipeline=("\${PIPESTATUS[@]}")')&&w.includes('controller_rc="\${controller_pipeline[0]}"')&&w.includes('stdout_tee_rc="\${controller_pipeline[1]}"'));
 check("workflow/failure-exit",w.includes('if [ "$controller_rc" -ne 0 ]; then exit "$controller_rc"; fi\n          exit "$stdout_tee_rc"'));
 check("workflow/no-duplicate-controller-stdout-cat",!w.includes('cat "$RUNNER_TEMP/p196-clock-boundary-seven-source-control/STDOUT.txt"'));
 check("workflow/always-preserve",w.includes('        if: always()')&&w.includes('p196-clock-boundary-seven-source-work/new-lib/')&&w.includes('retention-days: 90')&&w.includes('overwrite: false'));
 check("activation/unchanged-latch",unchanged.includes("validate_activation")&&activation.includes('"repeat run refused"')&&activation.includes('"activation exact two paths"'));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-independent-native7-core-template-comparison-v1",status:failures.length?"REVIEW_CHECK_FAILURE":"CORE_AND_INERT_TEMPLATE_SOURCE_CHECKS_PASS_FIXTURE_REVIEW_PENDING",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,old_blocks:old.length,current_blocks:cur.length,unchanged_blocks:unchanged.length,changed_blocks:changed.length,new_blocks:1,projection_regions:bd.projection_changes.length,integration_regions:bd.authentication_integration.length,configuration_operations:td.config_operations.length,workflow_regions:td.workflow_operations.length},checks,failures,unchanged,changed,complete_old_current_blocks:records,new_complete_block:by.get("authenticate_std2_original"),source_pins:{baseline:I.baseline.pin,current:I.current.pin,delta:I.delta.pin,embedded_projection_container:I.history.pin,embedded_projection:bd.projection_source,configuration:I.config.pin,workflow:I.workflow.pin,template_delta:I.templateDelta.pin,restoration:I.manifest.pin,basis:I.basis.pin},full_config_operations:td.config_operations,full_workflow_regions:td.workflow_operations,full_projection_regions:bd.projection_changes,full_integration_regions:bd.authentication_integration,qualification:"Source text and metadata comparisons only. No Python syntax, controller, fixture, payload, bounded decoding, original action acquisition, compiler, ref or activation action. Full fixture36 and final immutable boundary remain separate pending reviews. The restoration author is this reviewer; its independent metadata peer is assigned to frontier_audit."};
}
