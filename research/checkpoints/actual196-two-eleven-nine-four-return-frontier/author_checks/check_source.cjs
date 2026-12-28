"use strict";
function checkSource(inputs, helpers) {
  const {H,extract,declarations}=helpers;
  const checks=[],byId=Object.fromEntries(inputs.map(r=>[r.id,r]));
  const check=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
  const text=id=>{if(!byId[id])throw Error("Missing complete input "+id);return byId[id].content;};
  const json=id=>JSON.parse(text(id));
  check("complete-input-identities",Object.keys(byId).length===inputs.length);
  for(const r of inputs){const p=H(r.content);check("whole-input:"+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
  const source=text("current:sources/TwoElevenNineFourReturnFrontier.lean.txt");
  const audit=text("current:sources/ImportedAudit.lean.txt");
  const api=json("current-bound-api"),binding=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),delta=json("current:PARENT_TYPE_EXTENSION.json"),status=json("current:SOURCE_STATUS.json");
  const moduleName="P196.Actual196NongrowthAdjacency.TwoElevenNineFourReturnFrontier";
  const endpoint=moduleName+".actual196_two_eleven_nine_four_incoming";
  const ex=extract(source,audit,moduleName),decl=declarations(source);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("one-public-one-private",decl.length===2&&decl.filter(x=>!x.private).length===1&&decl[0].name==="two_eleven_nine_fourth_four_scalar");
  check("two-exact-direct-imports",eq(source.split("\n").filter(s=>s.startsWith("import ")),["import P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","import P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming"]));
  check("no-unproved-or-unavailable-tactic",!/\b(?:sorry|admit|by_contra|native_decide)\b|^\s*axiom\b/m.test(source));
  check("only-standard-current-options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&!source.includes("set_option linter.unusedVariables false"));
  check("exact-endpoint-inventory",eq(ex.endpoints,[endpoint])&&eq(api.endpoints,[endpoint]));
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
    check("current-map:"+map,eq(ex[map],api[map])&&eq(ex[map],binding[map]));
  }
  check("full-audit-exact",ex.raw_public_types[endpoint]===ex.raw_expanded_types[endpoint]);
  check("raw-and-trimmed-byte-lengths",H(ex.raw_public_types[endpoint]).bytes===1201&&ex.full_public_types[endpoint]===ex.raw_public_types[endpoint].trim());
  check("all-nine-callers",eq(ex.argument_order[endpoint],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&ex.explicit_argument_counts[endpoint]===9);
  check("audit-caller-exact",ex.calls[endpoint]?.name===endpoint&&eq(ex.calls[endpoint]?.args,ex.argument_order[endpoint]));
  check("numeric-imported-count",api.explicit_imported_types===1&&binding.explicit_imported_types===1&&api.full_type_count===1);
  check("source-axiom-command",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint]));
  check("audit-axiom-command",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint]));
  for(const k of ["source_origin","audit_origin","source_origin_commit","audit_origin_commit"]){
    check("strict-commit-alias:"+k,api[k]==="efee837d4a12296ba197ba1b2e64fb94df84e86b"&&binding[k]===api[k]);
  }
  for(const [kind,body] of [["source",source],["audit",audit]]){
    const p=H(body);check("actual-"+kind+"-binding",api[kind].commit===api.source_origin&&api[kind].path.endsWith(kind==="source"?"/sources/TwoElevenNineFourReturnFrontier.lean.txt":"/sources/ImportedAudit.lean.txt")&&api[kind].bytes===p.bytes&&api[kind].sha256===p.sha256&&api[kind].git_blob===p.git_blob&&eq(api[kind],binding[kind]));
  }
  const parentEx=extract(text("task19-source"),text("task19-audit"),"P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions");
  const parentName="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions.actual196_two_eleven_nine_incoming";
  check("accepted-parent-raw-type",parentEx.raw_public_types[parentName]===delta.parent_raw_type&&H(delta.parent_raw_type).bytes===1125);
  let forward=delta.parent_raw_type;
  for(const f of delta.frames){if(forward.split(f.before).length!==2)throw Error("Nonunique forward type frame");forward=forward.replace(f.before,f.after);}
  check("full-forward-type-extension",forward===ex.raw_public_types[endpoint]&&forward===delta.current_raw_type);
  let inverse=forward;
  for(const f of [...delta.frames].reverse()){if(inverse.split(f.after).length!==2)throw Error("Nonunique inverse type frame");inverse=inverse.replace(f.after,f.before);}
  check("full-inverse-preserves-all-parent-fields",inverse===parentEx.raw_public_types[parentName]);
  check("exact-two-type-frames",delta.frames.length===2&&delta.net_added_bytes===76&&H(forward).bytes-H(inverse).bytes===76);
  check("same-accepted-inversion-called-once",(source.match(/NongrowingReturnObstructions\.actual196_two_eleven_nine_incoming/g)||[]).length===1&&source.includes("k W d hcanon hW h0 h1 h2"));
  check("no-task19-inversion-reconstruction",!/\b(?:NgCell|ng_cell|actual_predecessor|growing_head)\b/.test(source));
  check("fourth-premise-normalized-on-copied-equation",source.includes("have hfour := he\n  rw [h3] at hfour"));
  check("free-bit-splits-preserve-both-scalar-arms",source.includes("rcases hsCases with rfl | rfl <;> rcases haCases with rfl | rfl <;>\n    rcases hbCases with rfl | rfl <;> omega")&&!/\blet\s+[sab]\s*:=/.test(decl[0].text));
  check("scalar-cases-exact",source.includes("(s = 0 ∧ x = 12 ∧ a = 1 ∧ b = 0) ∨\n      (s = 1 ∧ x = 11 ∧ a = 1 ∧ b = 1)"));
  check("all-original-proof-fields-reused",source.includes("exact ⟨hW6,hk,hstrict,p,s,x,a,b,hcanP,haP,hng,hnext,hjoin,\n      hs,hx,hab,hbb,hpre,hlow,hhigh,haq,hbq,he,hs0,hx12,ha1,hb0⟩"));
  check("four-selections-append",ex.raw_public_types[endpoint].endsWith("s = 0 ∧ x = 12 ∧ a = 1 ∧ b = 0 "));
  check("same-p-bound-call",source.includes("TwoElevenNineOneIncoming.actual196_one_five_fourteen_fourth_le_nine\n        (k-1) W p hcanP hW hp.1 hp.2.1 hp2"));
  check("same-p-fourth-eleven",source.includes("have hp3 : columnSum p W 3 = 11 := hp.2.2.2.trans hx11"));
  check("explicit-contradiction-elimination",source.includes("have hbad : False := by omega\n    exact False.elim hbad"));
  const accepted=json("task19-accepted-record");
  check("Task19-existing-native-record",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module==="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions"&&accepted.source_bytes===H(text("task19-source")).bytes&&accepted.source_sha256===H(text("task19-source")).sha256&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(r=>r.status==="PASS"));
  check("Task19-acceptance-reused-only",dep.consumed[0].status==="ALREADY_NATIVE_ACCEPTED_RECEIVED_GIT"&&dep.consumed[0].proof_replayed===false&&dep.consumed[0].raw_type===parentEx.raw_public_types[parentName]);
  const bex=extract(text("onefive14-source"),text("onefive14-audit"),"P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming");
  const brep=json("onefive14-genuine"),bapi=json("onefive14-api");
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
    check("existing-bound-whole-map:"+map,eq(bex[map],brep[map])&&eq(bex[map],bapi[map]));
  }
  const boundName="P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming.actual196_one_five_fourteen_fourth_le_nine";
  check("bound-exact-eight-caller-interface",bex.explicit_argument_counts[boundName]===8&&dep.consumed[1].full_type===bex.full_public_types[boundName]&&dep.consumed[1].raw_type===bex.raw_public_types[boundName]);
  check("bound-genuine-current-source",brep.reviewed_commit===byId["onefive14-source"].ref&&brep.status==="SOURCE_API_PASS_NATIVE_PENDING"&&brep.source.sha256===H(text("onefive14-source")).sha256&&brep.audit.sha256===H(text("onefive14-audit")).sha256);
  check("bound-native-pending-retained",brep.native_acceptance===false&&dep.consumed[1].status==="SOURCE_API_PASS_NATIVE_PENDING"&&dep.consumed[1].proof_replayed===false&&dep.consumed[1].new_review_credit===0);
  check("Task42-separate-custody-qualified",json("task42-accepted-metadata").status==="STANDALONE_ACCEPTED_MODULE"&&json("task42-admission").status==="CLOSED_VERIFIED_PUBLISHED"&&dep.task42_status.includes("separate accepted portable custody"));
  check("different-fourth-five-seven-api",text("onefivenine-source").includes("(hj : j ≤ 1)")&&text("onefivenine-source").includes("(h3 : columnSum d W 3 = 5+2*j)"));
  check("different-fourth-ten-api",text("onefivenineten-source").includes("(h3 : columnSum d W 3 = 10)"));
  const diagnostic=json("current:NEW_SCALAR_DIAGNOSTIC.json");
  check("new-diagnostic-saved-two-cases-only",diagnostic.assignments===152&&eq(diagnostic.satisfying,[{s:0,x:12,a:1,b:0},{s:1,x:11,a:1,b:1}])&&diagnostic.counterexamples.length===0&&diagnostic.passed===true);
  check("diagnostic-is-not-acceptance",status.new_diagnostic.executions===1&&status.new_diagnostic.qualifies_as_proof===false&&diagnostic.lean_executed===false);
  check("no-native-or-whole-genuine-upgrade",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&status.independent_genuine===false&&binding.native_acceptance===false&&binding.independent_genuine===false);
  check("strict-scope-and-remaining-gap",status.fixed_runtime_changed===false&&status.remaining_gap.includes("[1,5,9,12]")&&status.remaining_gap.includes("No exact exclusion"));
  check("prior-consultations-disclosed",status.participation.root.includes("proposed")&&status.participation.v1.includes("prior Task19")&&status.participation.r134.includes("cache-only"));
  check("no-intake-or-old-suite-actions",Object.values(status.actions).every(v=>v===0));
  const meta=json("current-core-git-metadata");
  check("actual-core-parent",meta.sha===api.source_origin&&meta.parents.length===1&&meta.parents[0].sha==="c7e48ed421863d64ea8bb7aeb213ab412eca1681");
  check("actual-core-ten-additions",meta.files.length===10&&meta.files.every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/actual196-two-eleven-nine-four-return-frontier/")));
  for(const kind of ["source","audit"]){const file=meta.files.find(x=>x.filename===api[kind].path);check("actual-core-leaf:"+kind,!!file&&file.sha===api[kind].git_blob);}
  return {schema:"p196-two-eleven-nine-four-author-checks-v1",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,input_count:inputs.length,input_bytes:inputs.reduce((n,r)=>n+r.bytes,0),lean_executed:false,old_diagnostic_replayed:false,new_diagnostic_reexecuted:false,independent_genuine:false,native_acceptance:false};
}
module.exports={checkSource};
