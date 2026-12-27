function verifyRepair(I,H,L) {
  const checks=[]; const ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name)};
  const old=I.old_source,current=I.current_source,repair=I.repair;
  ck("schema",I.schema==="p196-seven-six-nine-r1-boundary-input-v1");
  ck("actual_parent",JSON.stringify(I.commit.parents.map(x=>x.sha))===JSON.stringify(["4f213b22049fcdfb680909dc30ffcb709063797a"]));
  ck("actual_tree",I.commit.commit.tree.sha==="e3116e0fc29bfa8f485cad71adca5f0bd75968fd");
  ck("two_path_delta",I.delta.changes.length===2&&I.delta.changes.every(x=>[I.source_path,I.repair_path].includes(x.path)));
  ck("old_source_pin",H(old).git_blob==="8ddb34962f906da7110389674512164af11a528d");
  ck("current_source_pin",H(current).git_blob==="f701823627e6db722dba59524bb5dfa69db5d005");
  ck("current_source_bytes",H(current).bytes===10091);
  ck("current_source_sha256",H(current).sha256==="3030d7980850c8881a3c67ab0c0e25fa6b40c6a67d21e72c331bb8665831eefe");
  ck("audit_unchanged",H(I.audit).git_blob==="035791ef92cdcbfa34030f2fd80b4d029bb66b6f");
  let forward=old,inverse=current;
  for(const frame of repair.exact_frames) {
    ck("old_unique_frame_"+frame.i,old.split(frame.before).length===2);
    ck("new_unique_frame_"+frame.i,current.split(frame.after).length===2);
    forward=forward.replace(frame.before,frame.after);
    inverse=inverse.replace(frame.after,frame.before);
  }
  ck("exact_forward",forward===current); ck("exact_inverse",inverse===old);
  ck("exact_byte_delta",H(current).bytes-H(old).bytes===72);
  const O=L.declarations(old),N=L.declarations(current),A=L.auditExamples(I.audit);
  ck("declaration_count",O.length===11&&N.length===11);
  for(const d of O) ck("unchanged_type_"+d.name,N.find(x=>x.name===d.name)?.raw_type===d.raw_type);
  for(const d of O.filter(x=>x.name!=="growing_seven_six_nine_profile")) ck("unchanged_whole_"+d.name,N.find(x=>x.name===d.name)?.whole===d.whole);
  const pub=N.filter(x=>!x.private);
  ck("one_public_one_audit",pub.length===1&&A.length===1);
  ck("full_type_identity",pub[0].raw_type===A[0].raw_type);
  ck("seven_callers",JSON.stringify(L.explicitArguments(pub[0].raw_type))===JSON.stringify(["k","W","d","hcanon","h0","h1","h2"]));
  ck("no_holes_or_axioms",!(/\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*(axiom|opaque)\s|skipKernelTC/m.test(current+"\n"+I.audit)));
  ck("old_checks_historical",I.old_author_result.checks_passed===72&&I.old_author_result.checks_failed===0&&repair.old_author_checks72_historical);
  ck("no_false_native_failure",repair.native_failure_of_this_module_observed===false);
  ck("no_repeated_census",repair.current_scalar_census_reexecutions===0);
  ck("native_pending",repair.native_acceptance===false&&I.native_acceptance===false);
  return {schema:"p196-seven-six-nine-r1-boundary-check-v1",status:"AUTHOR_BOUNDARY_PASS_NATIVE_PENDING",source_commit:I.commit.sha,source:H(current),audit:H(I.audit),full_public_type:pub[0].raw_type,full_expanded_type:A[0].raw_type,checks,checks_passed:checks.length,checks_failed:0,original_author_checks72:"historical_not_reexecuted",scalar_census_reexecutions:0,accepted_module_builds:0,accepted_module_replays:0,lean_executed:false,native_acceptance:false,original196_status:"UNDECIDED"};
}
