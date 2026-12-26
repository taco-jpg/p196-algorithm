function checkSourcePacket(input, hash, parser) {
  const checks = [];
  function check(id, pass, details) { checks.push({id, pass: Boolean(pass), details}); }
  function same(a, b) { return JSON.stringify(a) === JSON.stringify(b); }
  function occurs(s, t) { return s.split(t).length - 1; }
  const source = input.source.content;
  const audit = input.audit.content;
  const declarations = parser.declarations(source);
  const publicDeclarations = declarations.filter(d => !d.private);
  const auditExamples = parser.auditExamples(audit);
  const byName = Object.fromEntries(declarations.map(d => [d.name, d]));
  const expectedCallers = ["k","W","d","hk","hcanon","hW","h0","h1","h2"];
  check("source-bytes-hashes", same(hash(source), {bytes:input.source.bytes,sha256:input.source.sha256,git_blob:input.source.git_blob}));
  check("audit-bytes-hashes", same(hash(audit), {bytes:input.audit.bytes,sha256:input.audit.sha256,git_blob:input.audit.git_blob}));
  check("foundation-only", same(source.match(/^import .+$/gm), ["import P196.Foundations.LychrelDigitSums"]));
  check("audit-import-current-module", same(audit.match(/^import .+$/gm), ["import "+input.module]));
  check("namespace-paired", source.includes("namespace "+input.module+"\n") && source.endsWith("end "+input.module+"\n"));
  check("strict-source-options", ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>source.includes(s)&&audit.includes(s)));
  check("no-unsafe-or-unavailable-tactics", !/\b(?:sorry|admit|native_decide|by_contra)\b/.test(source));
  check("no-new-axiom-or-opaque", !/^(?:axiom|opaque)\s/m.test(source));
  check("exact-full-three-public-order", same(publicDeclarations.map(d=>d.name),input.endpoints));
  check("three-literal-imported-audits", auditExamples.length===3);
  check("twelve-copied-private-blocks", input.donors.length===12 && new Set(input.donors.map(d=>d.name)).size===12);
  check("eighteen-private-three-public", declarations.length===21 && declarations.filter(d=>d.private).length===18 && publicDeclarations.length===3);
  for (const donor of input.donors) {
    const donorFile=input.donor_files.find(f=>f.commit===donor.origin.commit&&f.path===donor.origin.path);
    const original=donorFile&&parser.declarations(donorFile.content).find(d=>d.name===donor.name);
    const current=byName[donor.name];
    check("donor-"+donor.name+"-literal", Boolean(original&&current&&original.private&&current.private&&original.whole===donor.whole&&current.whole===donor.whole));
    check("donor-"+donor.name+"-hash", same(hash(donor.whole),donor.pin));
  }
  const receipt=JSON.parse(input.accepted_receipt.content);
  check("saved-acceptance-receipt-hash", same(hash(input.accepted_receipt.content),input.accepted_receipt.pin));
  check("accepted-six-ten-eighteen", receipt.accepted_module_count===6 && receipt.accepted_endpoint_count===10 && receipt.native_stage_count===18 && receipt.checks_failed===0);
  for (const file of input.donor_files) {
    check("donor-file-"+file.key+"-hash", same(hash(file.content),file.pin) && file.reported_git===file.pin.git_blob);
    const accepted=receipt.accepted.find(a=>a.source_sha256===file.pin.sha256&&a.source_bytes===file.pin.bytes);
    check("donor-file-"+file.key+"-accepted-source", Boolean(accepted && accepted.stage_receipts.length===3 && accepted.stage_receipts.every(s=>s.status==="PASS")));
  }
  check("full-source-assembly", input.assembly.preamble+input.assembly.donor_names.map(n=>input.donors.find(d=>d.name===n).whole).join("")+input.assembly.new_private_source+input.assembly.public_source+input.assembly.footer===source);
  let adapted=input.scalar_adaptation.before;
  for(const f of input.scalar_adaptation.patches) { check("scalar-forward-unique-"+f.before, occurs(adapted,f.before)===1); adapted=adapted.replace(f.before,f.after); }
  check("scalar-three-frame-forward", adapted===input.scalar_adaptation.after && adapted===byName.growing_six_after_nine.whole);
  for(const f of input.scalar_adaptation.patches.slice().reverse()) adapted=adapted.replace(f.after,f.before);
  check("scalar-three-frame-inverse", adapted===input.scalar_adaptation.before);
  check("one-new-scalar-diagnostic-only", input.scalar_diagnostic.execution_count===1 && input.scalar_diagnostic.result.executed_assignments===38 && input.scalar_diagnostic.result.antecedent_count===2 && input.scalar_diagnostic.result.failure_count===0 && input.scalar_diagnostic.result.old_diagnostics_reexecuted===false);
  check("new-diagnostic-source-pin", same(hash(input.scalar_diagnostic.program),input.scalar_diagnostic.program_pin));
  check("same-reflected-bit-in-six-growth", byName.growing_ten_six_zero_impossible.whole.includes("(p 1+carry p (L-2))/10") && byName.growing_ten_six_zero_impossible.whole.includes("(p 1+carry p (L-2))%10") && byName.growing_ten_six_zero_impossible.whole.includes("rcases hcases with hzero | hone"));
  check("fifteen-growth-remainder-bound", byName.growing_ten_fifteen_impossible.whole.includes("p 1 % 10 < 10") && byName.growing_ten_fifteen_impossible.whole.includes("growing_head_ten"));
  check("third-nine-actual-carry-bit", byName.nongrowing_ten_fifteen_nine.whole.includes("ng_0_1_9") && byName.nongrowing_ten_fifteen_nine.whole.includes("9+5*carry p 3") && byName.nongrowing_ten_fifteen_nine.whole.includes("carry_bounded p L ha.2.2.1 3"));
  for(let i=0;i<3;i++) {
    const d=publicDeclarations[i], ex=auditExamples[i], expected=input.public_expected[i];
    check("api-"+i+"-raw-type-literal", Boolean(ex&&d.raw_type===ex.raw_type));
    check("api-"+i+"-nine-callers", same(parser.explicitArguments(d.raw_type),expectedCallers));
    check("api-"+i+"-full-application", Boolean(ex&&ex.body.trim()==="by\n  exact "+input.module+"."+d.name+" "+expectedCallers.join(" ")));
    check("api-"+i+"-exact-inputs", d.raw_type.includes("(hk : 0 < k)") && d.raw_type.includes("(hW : 5 ≤ W)") && expected.target.every((v,j)=>d.raw_type.includes("(h"+j+" : columnSum d W "+j+" = "+v+")")));
    check("api-"+i+"-same-time-width-eight-fields", ["Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i",expected.prefix,expected.low,expected.high].every(s=>d.raw_type.includes(s)));
    check("api-"+i+"-one-actual-predecessor", occurs(d.body,"actual_predecessor k W d hk hcanon hW")===1);
    check("api-"+i+"-safe-width-orientation", d.body.includes("have hWL : W = L := by\n    simpa only [nextWidth,if_pos hng] using hwidth.symm\n  subst hWL"));
    check("api-"+i+"-all-column-join-retained", d.body.includes("hwidth,hcols,?_,?_,?_"));
    check("api-"+i+"-axiom-print-inside", source.indexOf("#print axioms "+d.name)>source.indexOf("theorem "+d.name) && source.indexOf("#print axioms "+d.name)<source.indexOf("end "+input.module));
    check("api-"+i+"-qualified-audit-print", audit.includes("#print axioms "+input.module+"."+d.name));
  }
  check("third-public-bit-bound-retained", publicDeclarations[2].raw_type.includes("∃ a : Nat, a ≤ 1 ∧") && publicDeclarations[2].body.includes("⟨r,carry (columnSum r W) 3,hab,"));
  check("outside-current-gate-and-archive", input.ownership.root_comment.body.includes("R134 is assigned the generic actual residuals [10,6,0], [10,15,0], and [10,15,9]") && input.limitations.ref_actions===0 && input.limitations.original_endpoint_calls===0);
  check("native-and-independent-review-pending", input.limitations.native_acceptance===false && input.limitations.independent_source_review===false);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-r134-ten-six-fifteen-author-checks-v1",status:failed.length?"STATIC_FAIL":"STATIC_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.id),native_execution:false,old_scalar_diagnostics_reexecuted:false};
}
