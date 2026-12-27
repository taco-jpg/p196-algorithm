function verifyCase38LowCarryPacket(files,H) {
  const records=[];
  const check=(name,pass,detail=null)=>records.push({name,pass:!!pass,detail});
  const read=p=>{if(typeof files[p]!=="string")throw Error("missing whole input "+p);return files[p];};
  const obj=p=>JSON.parse(read(p));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pins=p=>H.fingerprint(read(p));
  const srcPath="draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt";
  const src=read(srcPath), old=read("prior/Source.lean.txt"), audit=read("draft/FullTypeAudit.lean.txt");
  const delta=obj("SOURCE_DELTA.json"), types=obj("PUBLIC_TYPES.json"), rows=obj("DECLARATION_BINDINGS.json").declarations;
  const markers=obj("PHYSICAL_MARKERS.json").markers, prior=obj("prior/INDEPENDENT_SOURCE_REVIEW.json");
  const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1&&a.mode===b.mode;
  for (const row of obj("AUTHOR_DATA_INPUT_RECIPE.json").inputs) {
    check("whole_input:"+row.file,samePin(pins(row.file),row),row.file);
  }
  check("exact_before_source",samePin(H.fingerprint(old),delta.source_before));
  check("exact_after_source",samePin(H.fingerprint(src),delta.source_after));
  check("exact_operation_count",delta.operations.length===5);
  let forward=old;
  for(const op of delta.operations){
    check("unique_before:"+op.id,forward.split(op.before).length===2);
    check("before_pin:"+op.id,samePin(H.fingerprint(op.before),op.before_pin));
    check("after_pin:"+op.id,samePin(H.fingerprint(op.after),op.after_pin));
    forward=forward.replace(op.before,op.after);
  }
  check("complete_five_forward",forward===src);
  let inverse=src;
  for(const op of [...delta.operations].reverse()){
    check("unique_inverse:"+op.id,inverse.split(op.after).length===2);
    inverse=inverse.replace(op.after,op.before);
  }
  check("complete_five_inverse",inverse===old);
  check("physical_marker_count",markers.length===50);
  check("declaration_count",rows.length===49);
  for(let i=0;i<50;i++){
    check("before_marker_once:"+i,old.split(markers[i].text).length===2);
    check("after_marker_once:"+i,src.split(markers[i].text).length===2);
    if(i===49)continue;
    const span=s=>s.slice(s.indexOf(markers[i].text)+markers[i].text.length,s.indexOf(markers[i+1].text));
    const before=span(old),after=span(src),row=rows[i];
    check("declaration_identity:"+row.name,row.index===i+1&&row.name===markers[i].name);
    check("declaration_before_pin:"+row.name,samePin(H.fingerprint(before),row.before));
    check("declaration_after_pin:"+row.name,samePin(H.fingerprint(after),row.after));
    check("declaration_header:"+row.name,before.split(":=",1)[0]===after.split(":=",1)[0]&&samePin(H.fingerprint(before.split(":=",1)[0]),row.header));
    check("declaration_change_scope:"+row.name,(before!==after)===(i===37)&&row.body_changed===(i===37));
  }
  check("changed_declaration38",rows[37].name==="grand_predecessor_nineteen_bound");
  check("declaration39_unchanged",samePin(rows[38].before,rows[38].after)&&rows[38].name==="future_eighteen_eighteen_scalar");
  check("full_public_proof_unchanged",samePin(rows[48].before,rows[48].after));
  check("full_source_type_preserved",types.complete_source_type===prior.complete_source_type&&src.includes(types.complete_source_type));
  check("full_literal_type_preserved",types.complete_literal_audit_type===prior.complete_literal_audit_type&&audit.includes(types.complete_literal_audit_type));
  check("literal_audit_exact",audit===read("prior/FullTypeAudit.lean.txt")&&samePin(H.fingerprint(audit),types.audit));
  check("public_telescope_exact",types.public_telescope===prior.public_telescope);
  check("original17",types.original_binders===17&&prior.original_binders===17);
  check("original14",types.original_premises===14&&prior.original_premises===14);
  check("original_five",types.original_conclusion_implications===5&&prior.original_conclusion_implications===5);
  check("no_new_public_premises",types.additional_public_premises===0&&eq(types.new_public_premises,[]));
  check("same_import",src.split("\n")[0]===old.split("\n")[0]);
  check("same_current_source_print",src.slice(src.lastIndexOf("#print axioms"))===old.slice(old.lastIndexOf("#print axioms")));
  for(const api of obj("CURRENT_API_BINDINGS.json").apis){
    check("whole_API_preserved:"+api.name,old.includes(api.full_declaration)&&src.includes(api.full_declaration)&&samePin(H.fingerprint(api.full_declaration),api.pin));
    check("API_header:"+api.name,api.full_declaration.startsWith(api.full_header)&&api.private_same_module===true);
  }
  check("prior_Eq_trans_exists",(old.match(/\.trans\b/g)||[]).length===8);
  check("matched_step_exact_trans",src.includes("have hAl13 : carry A 13 = 0 := hLow13.trans hAh12"));
  for(const [n,k,goal] of [[14,13,0],[15,14,0],[16,15,0],[17,16,1]]){
    const text="  have hAl"+n+" : carry A "+n+" = "+goal+" := by\n    calc\n      carry A "+n+" = (A "+k+" + carry A "+k+") / 10 := row_low A "+k+"\n      _ = "+goal+" := by rw [hA"+k+", hAl"+k+"]\n";
    check("direct_low_successor:"+n,src.split(text).length===2);
    check("old_omega_removed:"+n,!src.includes("  have hAl"+n+" : carry A "+n+" = "+goal+" := by omega\n"));
  }
  const closure=obj("EXACT_SOURCE_CLOSURE.json");
  check("unchanged59_inputs",closure.accepted_inputs===59);
  check("same60_node_cone",closure.total_nodes===60&&closure.project_edges===97&&closure.standard_edges===5);
  check("one_unaccepted_target",closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3);
  check("preserved_historical_baseline",closure.baseline_source_commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
  check("no_sorry_admit",!/\b(?:sorry|admit)\b/.test(src));
  check("no_new_axiom",!/^axiom\s/m.test(src));
  check("uncompiled",types.compiled===false&&types.native_acceptance===null);
  const scope=obj("SOURCE_SCOPE.json");
  check("same300_limits",eq(scope.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864}));
  check("private_only_scope",scope.public_proof_changed===false&&scope.private_declarations_changed===1&&scope.new_declarations===0&&scope.physical_markers_unchanged===50);
  check("no_performance_claim",scope.performance_measured===false);
  check("no_native_execution",Object.values(scope.execution).every(x=>x===0));
  const claim=obj("ACTUAL_SOURCE_CLAIM.json").reported_snapshot;
  check("actual_claim",claim.taskId==="p196-r64-eighteenth-case-private38-carry-normalization-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798381019768&&claim.expiresAt===1798381919768);
  const auth=obj("prior/ROOT_SOURCE_AUTHENTICATION.json");
  check("prior_genuine_candidate",prior.candidate.commit==="cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4");
  check("prior_genuine_receipt_join",auth.review_commit==="16ef8c685adee57d987e12c6ca0cbd46492b49f7"&&auth.review_binding.sha256===pins("prior/INDEPENDENT_SOURCE_REVIEW.json").sha256);
  check("prior_full_readback_join",auth.readback_commit==="8530cc46554df3ca7ef0d423ff3dee61b62da31d"&&auth.readback_binding.sha256===pins("prior/SOURCE_REVIEW_READBACK.json").sha256);
  const failure=obj("actual_failure/ORIGINAL_FAILURE_ASSESSMENT.json"),ledger=obj("actual_failure/ORIGINAL_ACQUISITION_LEDGER.json");
  const run=obj("actual_failure/run.json"),log=read("actual_failure/COMPILE.log");
  check("actual_failed_source_exact",read("actual_failure/Source.lean.txt")===old);
  check("actual_failed_audit_exact",read("actual_failure/FullTypeAudit.lean.txt")===audit);
  check("actual_log_full_pin",pins("actual_failure/COMPILE.log").bytes===5952&&pins("actual_failure/COMPILE.log").sha256==="e2625c00b9dfd870862880aadaa0528071f7afd45f06b7e851c9ca077c31996a");
  check("actual_return1",run.stages.length===1&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1&&run.stages[0].seconds===72.920291684);
  check("actual_no_completed_target",run.targets.length===0);
  check("actual_failed_head",run.source_commit==="ca76df91ab373b27cfb9df17a0fd5221af7f7387");
  check("actual_private38",failure.exact_source_location.private_declaration==="grand_predecessor_nineteen_bound"&&failure.exact_source_location.declaration_index===38);
  const errs=[...log.matchAll(/\.lean:(\d+):(\d+): error: omega could not prove the goal:/g)].map(x=>[Number(x[1]),Number(x[2])]);
  check("five_actual_errors",eq(errs,[[1491,36],[1495,36],[1510,36],[1525,36],[1542,36]]));
  const ml=log.split("\n").filter(x=>x.startsWith("P196_CASE59_DECLARATION_PROGRESS "));
  check("all50_original_markers",ml.length===50&&ml[49]==="P196_CASE59_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49");
  check("failed_axioms_qualified",log.includes("sorryAx")&&failure.sorryAx_from_failed_elaboration===true);
  check("closed_original_only",ledger.original_log.used===1&&ledger.original_artifact.used===0&&ledger.decoder_invocations===1&&ledger.success_verifier_invocations===0);
  check("Root_original_owner",ledger.original_intake_owner==="Root64");
  const failed=records.filter(x=>!x.pass);
  return{schema:1,status:failed.length?"FAIL":"PASS_SOURCE_ONLY_STRUCTURAL_DATA",check_count:records.length,failed:failed.length,failed_records:failed,checks:records,execution:{Lean:0,controller:0,model:0,finite_domain_enumeration:0,original_acquisition:0,refs:0},native_acceptance:null};
}
