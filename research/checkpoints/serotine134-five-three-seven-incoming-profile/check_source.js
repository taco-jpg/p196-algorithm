function checkSourcePacket(input, hash, parser) {
  const checks=[];
  function check(id,pass) { checks.push({id,pass:!!pass}); }
  function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function occurs(s,t) { return s.split(t).length-1; }
  const s=input.source.content,a=input.audit.content;
  const ds=parser.declarations(s),pub=ds.filter(d=>!d.private),ex=parser.auditExamples(a);
  const by=Object.fromEntries(ds.map(d=>[d.name,d]));
  check("source-complete-pin",same(hash(s),{bytes:input.source.bytes,sha256:input.source.sha256,git_blob:input.source.git_blob}));
  check("audit-complete-pin",same(hash(a),{bytes:input.audit.bytes,sha256:input.audit.sha256,git_blob:input.audit.git_blob}));
  check("foundation-only-import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  check("audit-current-module-import",same(a.match(/^import .+$/gm),["import "+input.module]));
  check("paired-namespace",s.includes("namespace "+input.module+"\n")&&s.endsWith("end "+input.module+"\n"));
  check("strict-options-retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&a.includes(x)));
  check("no-placeholder-or-unavailable-tactic",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s));
  check("no-new-axiom-or-opaque",!/^(?:axiom|opaque)\s/m.test(s));
  check("public-order-full-three",same(pub.map(d=>d.name),input.endpoints)&&ex.length===3);
  check("twenty-four-private-three-public",ds.length===27&&ds.filter(d=>d.private).length===24&&pub.length===3);
  check("twelve-unique-private-donors",input.donors.length===12&&new Set(input.donors.map(d=>d.name)).size===12);
  for(const d of input.donors) {
    const f=input.donor_files.find(f=>f.commit===d.origin.commit&&f.path===d.origin.path);
    const old=f&&parser.declarations(f.content).find(x=>x.name===d.name);
    check("literal-private-donor-"+d.name,!!old&&old.private&&by[d.name].private&&old.whole===d.whole&&by[d.name].whole===d.whole);
    check("donor-block-pin-"+d.name,same(hash(d.whole),d.pin));
  }
  const receipts=input.accepted_receipts.map(r=>JSON.parse(r.content));
  input.accepted_receipts.forEach((r,i)=>check("saved-receipt-"+i+"-complete-pin",same(hash(r.content),r.pin)&&r.reported_git===r.pin.git_blob));
  check("saved-six-acceptance-counts",receipts[0].accepted_module_count===6&&receipts[0].accepted_endpoint_count===10&&receipts[0].native_stage_count===18&&receipts[0].checks_failed===0);
  check("saved-four-acceptance-counts",receipts[1].accepted_module_count===4&&receipts[1].accepted_endpoint_count===5&&receipts[1].native_stage_count===12&&receipts[1].checks_failed===0);
  const accepted=receipts.flatMap(r=>r.accepted);
  for(const f of input.donor_files) {
    check("donor-file-pin-"+f.key,same(hash(f.content),f.pin)&&f.reported_git===f.pin.git_blob);
    const r=accepted.find(r=>r.source_sha256===f.pin.sha256&&r.source_bytes===f.pin.bytes);
    check("donor-native-source-tie-"+f.key,!!r&&r.stage_receipts.length===3&&r.stage_receipts.every(s=>s.status==="PASS"));
  }
  const as=input.assembly;
  check("whole-source-assembly",as.preamble+as.donor_names.map(n=>input.donors.find(d=>d.name===n).whole).join("")+as.new_scalars+as.profile_parts.join("")+as.public_parts.join("")+as.footer===s);
  check("two-current-scalar-adaptations",input.scalar_adaptations.length===2);
  for(const ad of input.scalar_adaptations) {
    const f=input.donor_files.find(f=>f.key===ad.donor_file_key);
    check(ad.name+"-original-frame",parser.declarations(f.content).find(d=>d.name===ad.donor_name).whole===ad.before&&same(hash(ad.before),ad.before_pin));
    let fw=ad.before,unique=true;
    for(const p of ad.patches) { unique=unique&&occurs(fw,p.before)===1;fw=fw.replace(p.before,p.after); }
    check(ad.name+"-three-unique-forward-frames",ad.patches.length===3&&unique&&fw===ad.after&&fw===by[ad.name].whole);
    let inv=ad.after;unique=true;
    for(const p of [...ad.patches].reverse()) { unique=unique&&occurs(inv,p.after)===1;inv=inv.replace(p.after,p.before); }
    check(ad.name+"-complete-inverse",unique&&inv===ad.before&&same(hash(ad.after),ad.after_pin));
    check(ad.name+"-literal-proof-body",parser.declarations(ad.before)[0].body===parser.declarations(ad.after)[0].body);
  }
  const diag=input.scalar_diagnostic;
  check("new-only-diagnostic-once",diag.execution_count===1&&diag.result.executions===1&&diag.result.assignments===992&&diag.result.antecedents===27&&diag.result.failures===0&&diag.result.proof_or_orbit_census===false);
  check("five-new-diagnostic-statements",same(diag.result.checks.map(c=>c.name),["ng_one_one_zero_ten","ng_one_one_fourteen","growing_five_seven_second","growing_five_seven_third","delayed_two_eleven_at_most_three"])&&diag.result.checks.every(c=>c.pass));
  check("diagnostic-code-pin",same(hash(diag.program),diag.program_pin));
  check("old-wrap-proof-reused",by.nongrowing_five_seven_nine_affine.body.includes("ng_five_nine_third")&&by.nongrowing_five_seven_nine_affine.body.includes("have hl3 : carry p 3 = 1"));
  check("b-one-ng-fourteen-cell",by.nongrowing_five_seven_nine_affine.body.includes("ng_one_one_fourteen")&&by.nongrowing_five_seven_nine_affine.body.includes("rcases hcases with rfl | rfl"));
  check("growing-five-three-high-bit-split",by.growing_five_three_impossible.body.includes("carry p (L-1) = 0 ∨ carry p (L-1) = 1")&&by.growing_five_three_impossible.body.includes("rcases hcases with hzero | hone"));
  check("growing-second-same-reflected-cut",by.growing_five_seven_base.body.includes("carry p (L-1) = (p 1+carry p (L-2))/10")&&by.growing_five_seven_base.body.includes("(p 0+carry p (L-1))%10"));
  for(const n of ["growing_five_seven_ten","growing_five_seven_nine_affine"]) {
    check(n+"-same-third-cuts",by[n].body.includes("carry p 3 = (p 2+carry p 2)/10")&&by[n].body.includes("carry p (L-2) = (p 2+carry p (L-3))/10")&&by[n].body.includes("(p 1+carry p (L-2))%10"));
  }
  check("growing-fourteen-excluded-by-delay-bound",by.growing_five_seven_nine_affine.body.includes("delayed_two_eleven_at_most_three")&&by.growing_five_seven_nine_affine.body.includes("have hbzero : b = 0 := by omega"));
  for(let i=0;i<3;i++) {
    const d=pub[i],e=ex[i],want=input.public_expected[i];
    check("api-"+i+"-raw-audit-type",!!e&&d.raw_type===e.raw_type);
    check("api-"+i+"-complete-caller-order",same(parser.explicitArguments(d.raw_type),want.callers));
    check("api-"+i+"-literal-audit-application",!!e&&e.body.trim()==="by\n  exact "+input.module+"."+d.name+" "+want.callers.join(" "));
    check("api-"+i+"-current-guards",d.raw_type.includes("(hk : 0 < k)")&&d.raw_type.includes("(hcanon : Canonical (orbit 196 k) d W)")&&d.raw_type.includes("(hW : 5 ≤ W)")&&want.target.every((v,j)=>d.raw_type.includes("(h"+j+" : columnSum d W "+j+" = "+v+")")));
    check("api-"+i+"-one-same-actual-predecessor",occurs(d.body,"actual_predecessor k W d hk hcanon hW")===1);
    check("api-"+i+"-complete-join-export",d.raw_type.includes("∀ i : Nat, i < W →")&&d.raw_type.includes("= columnSum d W i")&&d.body.includes("hwidth,hcols"));
    check("api-"+i+"-source-axiom-print",s.indexOf("#print axioms "+d.name)>s.indexOf("theorem "+d.name)&&s.indexOf("#print axioms "+d.name)<s.indexOf("end "+input.module));
    check("api-"+i+"-audit-axiom-print",a.includes("#print axioms "+input.module+"."+d.name));
    if(i===0) {
      check("api-zero-same-width-eight-fields",["Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W",want.predecessor,want.low,want.high].every(x=>d.raw_type.includes(x)));
      check("api-zero-derived-six-width",d.raw_type.includes("6 ≤ W ∧")&&d.body.includes("ha.2.2.2.2 2")&&d.body.includes("rw [hp2] at heven"));
      check("api-zero-safe-width-substitution",d.body.includes("have hWL : W = L := by")&&d.body.includes("using hwidth.symm\n  subst hWL"));
    } else {
      check("api-"+i+"-same-common-fields",["Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L) ∧ 4 ≤ L","nextWidth (columnSum r L) L = W"].every(x=>d.raw_type.includes(x)));
      check("api-"+i+"-both-modes",d.raw_type.includes(") ∨")&&d.body.includes("by_cases hng")&&d.body.includes("Or.inl")&&d.body.includes("Or.inr"));
      check("api-"+i+"-complete-ng-profile",[want.ng.prefix,want.ng.low,want.ng.high,"L = W"].every(x=>d.raw_type.includes(x)));
      check("api-"+i+"-complete-g-profile",[want.g.prefix,want.g.low,want.g.high,"L+1 = W ∧ 5 ≤ L","a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1"].every(x=>d.raw_type.includes(x)));
      check("api-"+i+"-both-small-width-corners",d.raw_type.includes("(L = 5 → "+want.g.center+" ∧ h = a)")&&d.raw_type.includes("(L = 6 → h = c)"));
      check("api-"+i+"-width-four-reflection",d.body.includes("columnSum_symmetric r L 1")&&d.body.includes("have hi : L-1-1 = 2")&&d.body.includes("rw [hi,hp1,hp2] at hs"));
      check("api-"+i+"-center-and-identical-carry-indices",d.body.includes("ha.2.2.2.2 2")&&d.body.includes("have hi : L-3 = 2")&&d.body.includes("have hi : L-3 = 3"));
    }
  }
  check("affine-bit-caller-and-growth-zero",pub[2].raw_type.includes("(hb : b ≤ 1)")&&pub[2].raw_type.includes("(b = 0 ∧ carry (columnSum r L) L = 1"));
  check("affine-ng-zero-width-seven",pub[2].raw_type.includes("(b = 0 → 7 ≤ W)")&&pub[2].body.includes("have hz2 : carry (columnSum r L) 2 = 0")&&pub[2].body.includes("have hz3 : carry (columnSum r L) 3 = 0")&&pub[2].body.includes("rw [hl2] at hz2")&&pub[2].body.includes("rw [hl3] at hz3"));
  const api=input.public_api_inspection;
  check("accepted-public-clock-source-pin",same(hash(api.content),api.pin)&&api.reported_git===api.pin.git_blob);
  const clock=parser.declarations(api.content).find(d=>d.name===api.public_name);
  check("accepted-public-clock-type-preserved",!!clock&&!clock.private&&clock.raw_type===api.type&&api.type.includes("(v q : Nat → Nat)")&&api.type.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
  check("no-public-clock-proof-copy-or-import",api.imported_in_current===false&&!s.includes("two_incoming_two_eleven_clock"));
  check("bounded-claim-readback",input.ownership.issue===505&&input.ownership.comment===8086959716&&input.ownership.complete_claim_readback.exact===true&&input.ownership.claim.includes("[5,3,0], [5,7,10], and [5,7,9+5*b]"));
  check("authorship-symbolic-feedback-distinct",input.participation.author==="R134 / verification_access"&&input.participation.R126.source_approval===false&&input.participation.R126.census===false);
  check("native-independent-review-pending",input.limitations.source_only===true&&input.limitations.native_acceptance===false&&input.limitations.independent_source_review===false);
  check("no-restricted-actions-or-old-census",["original_endpoint_calls","binary_reads","validator_or_intake_invocations","ref_actions"].every(k=>input.limitations[k]===0)&&input.limitations.old_scalar_diagnostics_reexecuted===false);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-r134-five-three-seven-author-checks-v1",status:failed.length?"STATIC_FAIL":"STATIC_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.id),native_execution:false,scalar_diagnostic_reexecuted:false};
}
