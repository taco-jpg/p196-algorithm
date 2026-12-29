function verifyTwelveMiddleRepair(files, H, declarationSpans) {
  const rows=[];
  const check=(name,pass)=>rows.push({name,pass:!!pass});
  const source=files["source/OneEightLow111TwelveMiddleSuccessor.lean"];
  const audit=files["source/OneEightLow111TwelveMiddleSuccessorAudit.lean"];
  const old=files["history/ORIGINAL_SOURCE.lean"],initial=files["history/INITIAL_REFACTOR.lean"];
  const delta=JSON.parse(files["PROOF_DELTA.json"]),iface=JSON.parse(files["PUBLIC_INTERFACES.json"]);
  const before=declarationSpans(old),after=declarationSpans(source),name="same_twelve_middle_low011_support";
  const samePin=(text,p)=>{const h=H.fingerprint(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===(p.git_blob_sha1||p.blob);};
  check("original-source-identity",H.fingerprint(old).git_blob_sha1==="e6be8d7f5f88fa546dcbdecdf31cfe88a51a8a4d");
  check("current-source-identity",H.fingerprint(source).git_blob_sha1==="378a74577970ac8eb16f228b08a0dbbebcf67178");
  check("full-audit-byte-identity",H.fingerprint(audit).git_blob_sha1==="f4330bd39de8c0438734f7f7e5ebaada1c809dab");
  check("delta-old-whole-pin",samePin(old,delta.original));
  check("delta-current-whole-pin",samePin(source,delta.current));
  check("delta-audit-whole-pin",samePin(audit,delta.audit));
  check("seventeen-exact-source-groups",delta.groups.length===17);
  let forward=old;
  for(const g of delta.groups){
    check("forward-unique:"+g.id,forward.split(g.before).length-1===g.occurrences&&g.occurrences===1);
    forward=forward.replace(g.before,g.after);
  }
  check("whole-forward",forward===source);
  let inverse=source;
  for(const g of [...delta.groups].reverse()){
    check("inverse-unique:"+g.id,inverse.split(g.after).length-1===g.occurrences&&g.occurrences===1);
    inverse=inverse.replace(g.after,g.before);
  }
  check("whole-inverse",inverse===old);
  check("nineteen-original-declarations",before.length===19);
  check("twentynine-current-declarations",after.length===29);
  check("unique-current-declaration-names",new Set(after.map(x=>x.name)).size===29);
  for(const d of before){
    const current=after.find(x=>x.name===d.name);
    check("original-header:"+d.name,!!current&&current.header===d.header);
    if(d.name!==name)check("original-body:"+d.name,!!current&&current.whole===d.whole);
  }
  const originalPublic=before.filter(x=>!x.private&&x.kind==="theorem"),currentPublic=after.filter(x=>!x.private&&x.kind==="theorem");
  check("only-original-public-theorems",JSON.stringify(currentPublic.map(x=>x.name))===JSON.stringify(originalPublic.map(x=>x.name)));
  check("both-exact-public-interface-rows",iface.public_contracts.length===2&&iface.public_contracts.every(x=>x.byte_exact&&x.old_header===x.current_header));
  check("original-eighteen-seventeen-arities",JSON.stringify(iface.public_contracts.map(x=>x.arguments))==="[18,17]");
  const commands=raw=>raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  check("exact-four-original-source-commands",commands(source).length===4&&JSON.stringify(commands(source))===JSON.stringify(commands(old)));
  check("exact-four-full-audit-commands",commands(audit).length===4&&JSON.stringify(commands(audit))===JSON.stringify(iface.audit_commands));
  check("two-full-literal-declarations",(audit.match(/^theorem literal_/gm)||[]).length===2);
  const imports=raw=>raw.split("\n").filter(x=>x.startsWith("import "));
  check("same-single-accepted-provider",JSON.stringify(imports(source))==='["import OneEightLow111SmallSurvivorSuccessor"]'&&JSON.stringify(imports(old))===JSON.stringify(imports(source)));
  check("same-strict-source-options",JSON.stringify(source.match(/^set_option .*$/gm))===JSON.stringify(old.match(/^set_option .*$/gm)));
  check("no-bypass-or-placeholder",!/\b(?:sorry|admit|unsafe|native_decide)\b|^axiom /m.test(source));
  check("no-diagnostic-command-in-repair",!source.includes("run_cmd")&&!source.includes("BEFORE_DECLARATION")&&!source.includes("P196_TWELVE_MIDDLE_238_DECLARATION_PROGRESS"));
  const helpers=after.filter(x=>!before.some(y=>y.name===x.name));
  check("exact-ten-private-scalar-helpers",helpers.length===10&&helpers.every(x=>x.private&&x.kind==="theorem"));
  for(const d of helpers){
    check("Nat-only-header:"+d.name,!/Admissible|carry |nextColumns|Matched |Mismatch |→ Nat/.test(d.header));
    check("arithmetic-only-body:"+d.name,!/carry |nextColumns|Admissible|Matched |Mismatch /.test(d.body));
    check("helper-used-in-original-support:"+d.name,after.find(x=>x.name===name).body.includes(d.name));
  }
  const support=after.find(x=>x.name===name).body;
  check("no-large-context-omega-in-support",!/\bomega\b/.test(support));
  check("same-original-state-retained",support.includes("have originalState := state")&&support.includes("exact ⟨originalState,room,aBit,bBit,cBit,tBalance,rBalance,currentBalance,"));
  check("same-actual-row-conclusion",support.includes("nextT,nextR,nextQ,highU.symm,highT.symm,highR.symm"));
  check("same-phase-witness-retained",support.includes("nextBounds.1,nextBounds.2,rows,phase,"));
  check("same-lower-ancestor-call",support.includes("P U W j hP roomAfter hGrowP hPU lowerAt).2"));
  check("same-matched-ancestor-call",support.includes("same_matched_ancestor_phase_step P U W i base"));
  check("minimum-witness-preserved",support.includes("nextBase,nextBound,baseSum,nextMatched,uFour,tNine,rNine,qEighteen"));
  check("maximum-witness-preserved",support.includes("Or.inl ⟨nextBase,nextBound,selected.1,nextMatched,selected.2⟩")&&support.includes("Or.inr ⟨selected.1,upper,selected.2⟩"));
  check("minimum-only-small-contradiction",support.includes("middle_lower_emission_bound (U (j+1)) nextBase value")&&support.includes("Nat.le_trans followingLarge followingSmall"));
  check("reflected-bit-and-room-retained",support.includes("middle_terminal_cut W L j hLW room roomAfter")&&support.includes("one.symm.trans zero"));
  check("q-bit-equality-explicit",support.includes("rw [qActual]\n      exact middle_bit_choices nc ncBit"));
  check("exact-typed-lower-nine-bound",support.includes("simpa only [value] using (Nat.le_refl 9)"));
  const refinement=JSON.parse(files["history/PREFREEZE_EXACT_TERM_REFINEMENT.json"]);
  check("initial-refactor-whole-pin",samePin(initial,refinement.initial));
  let refined=initial;
  for(const g of refinement.changes){check("prefreeze-refinement:"+g.id,refined.split(g.before).length-1===1);refined=refined.replace(g.before,g.after);}
  check("prefreeze-refinement-exact-final",refined===source);
  let inverseInitial=source;for(const g of [...refinement.changes].reverse())inverseInitial=inverseInitial.replace(g.after,g.before);
  check("prefreeze-refinement-inverse",inverseInitial===initial);
  const markers=files["evidence/DIAGNOSTIC_MARKERS.jsonl"],expected=JSON.parse(files["reference/EXPECTED_DIAGNOSTIC_MARKERS.json"]);
  check("actual-markers-whole-identity",H.fingerprint(markers).git_blob_sha1==="1a34404272a908dc4aee3b95fc972f5dc83cbced"&&H.fingerprint(markers).bytes===2893);
  const lines=markers.trimEnd().split("\n"),actual=lines.map(x=>JSON.parse(x));
  check("actual-marker-count36",actual.length===36&&expected.length===41);
  check("exact-expected-prefix",markers===expected.slice(0,36).join("\n")+"\n");
  check("last-marker-is-before-support",actual.at(-1).sequence===35&&actual.at(-1).phase==="BEFORE_DECLARATION"&&actual.at(-1).declaration===name);
  const evidence=JSON.parse(files["EVIDENCE_BINDINGS.json"]);
  check("opaque-raw-receipt-identity",evidence.raw_diagnostic_receipt.git_blob_sha1==="8e60c9e2161ea8ccf475f6c0d817887be5f314bd"&&evidence.raw_diagnostic_receipt.bytes===322402&&evidence.raw_receipt_treated_as_opaque===true);
  check("actual-diagnostic-no-admission",evidence.parent_reported_actual.admitted===false&&evidence.parent_reported_actual.marked_object_preserved===false&&evidence.parent_reported_actual.replay_started===false&&evidence.parent_reported_actual.full_audit_started===false);
  check("distinct-diagnostic-original-budgets",evidence.parent_reported_actual.diagnostic_source_cutoff_seconds==="120.036284126"&&evidence.parent_reported_actual.original_separate_compile_seconds==="600.030204201");
  check("no-causal-localization-claim",evidence.qualification.includes("does not causally localize")&&evidence.qualification.includes("not proof acceptance"));
  check("prior-genuine-source-receipt-whole",H.fingerprint(files["reference/PRIOR_SOURCE_REVIEW.json"]).git_blob_sha1==="be3a6a74217aa1d2b8b4564e1936e92f74492c27");
  check("prior-genuine-source-descriptor-whole",H.fingerprint(files["reference/PRIOR_SOURCE_DESCRIPTOR.json"]).git_blob_sha1==="50cfe1d18b0bd19625072ab7bbf66cdf54e9b227");
  check("prior-genuine-source-readback-whole",H.fingerprint(files["reference/PRIOR_SOURCE_READBACK.json"]).git_blob_sha1==="122fd4ec2645e145319851a167e3ac41b54b7778");
  check("exact-ancestor-contract-reference",H.fingerprint(files["reference/ActualAncestorPhaseClosure.lean"]).git_blob_sha1==="fdceba699779055a93892e2d2d2a0c128eace654");
  check("same-accepted-repaired228-source",H.fingerprint(files["reference/AcceptedSmallSurvivorSuccessor.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f");
  check("no-authority-in-source-delta",delta.status==="SOURCE_ONLY_UNCOMPILED"&&delta.limits_changes===0&&delta.source_header_changes===0&&delta.public_type_changes===0&&delta.audit_changes===0);
  return {schema:"p196-twelve-middle-current-repair-author-checks-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,native:0,provider:0,diagnostic:0,source_suite_reruns:0,prior254_22_rerun:false,raw_native_receipt_parse:false};
}
return verifyTwelveMiddleRepair;