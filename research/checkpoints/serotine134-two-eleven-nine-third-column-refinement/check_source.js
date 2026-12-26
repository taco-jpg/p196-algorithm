function checkSourcePacket(input,hash,parser) {
  const checks=[],s=input.source.content,a=input.audit.content;
  function check(id,pass){checks.push({id,pass:!!pass});}
  function same(x,y){return JSON.stringify(x)===JSON.stringify(y);}
  function count(x,y){return x.split(y).length-1;}
  const ds=parser.declarations(s),pub=ds.filter(d=>!d.private),ex=parser.auditExamples(a),d=pub[0];
  const by=Object.fromEntries(ds.map(d=>[d.name,d]));
  check("source-pin",same(hash(s),{bytes:input.source.bytes,sha256:input.source.sha256,git_blob:input.source.git_blob}));
  check("audit-pin",same(hash(a),{bytes:input.audit.bytes,sha256:input.audit.sha256,git_blob:input.audit.git_blob}));
  check("two-direct-imports",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]));
  check("audit-import",same(a.match(/^import .+$/gm),["import "+input.module]));
  check("namespace",s.includes("namespace "+input.module+"\n")&&s.endsWith("end "+input.module+"\n"));
  check("strict-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&a.includes(x)));
  check("no-placeholder-or-unavailable-tactic",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s));
  check("no-new-axiom-or-opaque",!/^(?:axiom|opaque)\s/m.test(s));
  check("one-public-seven-private",ds.length===8&&pub.length===1&&d.name===input.endpoint&&ds.filter(d=>d.private).length===7);
  check("six-unique-private-donors",input.donors.length===6&&new Set(input.donors.map(d=>d.name)).size===6);
  for(const donor of input.donors){
    const f=input.donor_files.find(f=>f.commit===donor.origin.commit&&f.path===donor.origin.path);
    const old=f&&parser.declarations(f.content).find(d=>d.name===donor.name);
    check("literal-donor-"+donor.name,!!old&&old.private&&by[donor.name].private&&old.whole===donor.whole&&by[donor.name].whole===donor.whole);
    check("donor-pin-"+donor.name,same(hash(donor.whole),donor.pin));
  }
  const accepted=input.accepted_receipts.flatMap(r=>JSON.parse(r.content).accepted);
  input.accepted_receipts.forEach((r,i)=>check("saved-receipt-"+i,same(hash(r.content),r.pin)&&r.reported_git===r.pin.git_blob));
  for(const f of input.donor_files){
    check("donor-file-"+f.key,same(hash(f.content),f.pin)&&f.reported_git===f.pin.git_blob);
    const r=accepted.find(r=>r.source_sha256===f.pin.sha256&&r.source_bytes===f.pin.bytes);
    check("accepted-source-tie-"+f.key,!!r&&r.stage_receipts.length===3&&r.stage_receipts.every(s=>s.status==="PASS"));
  }
  const p=input.public_clock,clock=parser.declarations(p.content).find(d=>d.name==="two_incoming_two_eleven_clock");
  check("public-provider-pin",same(hash(p.content),p.pin)&&p.reported_git===p.pin.git_blob);
  check("public-eleven-type",!!clock&&!clock.private&&clock.raw_type===p.raw_type&&parser.explicitArguments(clock.raw_type).length===11);
  check("profile-definition",parser.declarations(p.content).find(d=>d.name==="TwoElevenIncomingClockProfile").whole===p.profile_definition);
  check("provider-status-attributed",p.acceptance_report.id===8091993086&&p.acceptance_report.body.includes("Original239")&&p.acceptance_report.body.includes("de62e572a9d6af2923f32d0bfae5fc05f6698354")&&p.object_custody.includes("Unresolved"));
  check("one-direct-public-clock-call",count(d.body,p.full_name)===1&&d.body.includes("v q V Q hv hq hVQ hvq hW h0 h1"));
  check("no-public-proof-copy",!ds.some(x=>x.name==="two_incoming_two_eleven_clock"||x.name==="TwoElevenIncomingClockProfile"));
  const oldHeader=clock.raw_type.slice(0,clock.raw_type.lastIndexOf(" :\n")).trimEnd();
  const newHeader=d.raw_type.slice(0,d.raw_type.indexOf("    (h2")).trimEnd();
  check("original-eleven-types-literal",oldHeader===newHeader);
  check("only-added-third-nine-caller",same(parser.explicitArguments(d.raw_type),input.caller_order)&&same(input.caller_order,["v","q","V","Q","hv","hq","hVQ","hvq","hW","h0","h1","h2"])&&d.raw_type.includes("(h2 : nextColumns q Q 2 = 9)"));
  check("raw-audit-equality",ex.length===1&&ex[0].raw_type===d.raw_type);
  check("twelve-caller-audit",ex[0].body.trim()==="by\n  exact "+input.module+"."+input.endpoint+" "+input.caller_order.join(" "));
  check("source-axiom-print",s.indexOf("#print axioms "+input.endpoint)>s.indexOf("theorem "+input.endpoint)&&s.indexOf("#print axioms "+input.endpoint)<s.indexOf("end "+input.module));
  check("audit-axiom-print",a.includes("#print axioms "+input.module+"."+input.endpoint));
  check("same-rows-and-full-join",["Admissible V v ∧ Admissible Q q","V+1 = Q","nextWidth v V = Q","∀ i, i < Q → nextColumns v V i = q i","nextWidth q Q = Q"].every(x=>d.raw_type.includes(x)));
  check("no-row-reselection",!/\b(?:canonical_exists|actual_predecessor|orbit)\b/.test(s));
  check("derived-widths-not-callers",d.raw_type.includes("6 ≤ V ∧ 7 ≤ Q")&&!newHeader.includes("6 ≤ V")&&!newHeader.includes("7 ≤ Q"));
  check("q-third-and-cuts",["[1,5,9+5*b]","[0,0,0,b]","[0,0,1,1]"].every(x=>d.raw_type.includes(x)));
  check("zero-branch-full-profile",["[10,4+9*a,5+9*c]","[0,1,a,c]","[1,a,c,h]","a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1","(V = 6 → h = c)"].every(x=>d.raw_type.includes(x)));
  check("one-wrap-full-profile",["b = 1 ∧ 7 ≤ V ∧ 8 ≤ Q","[10,4,9]","[0,1,0,0]","[1,0,1,1]"].every(x=>d.raw_type.includes(x)));
  check("both-cases-retained",d.raw_type.includes(") ∨")&&d.body.includes("by_cases hbzero : carry q 3 = 0")&&d.body.includes("Or.inl")&&d.body.includes("Or.inr"));
  check("q-exact-nine-direct",d.body.includes("ng_0_1_9")&&d.body.includes("ng_cell q Q 2 0 1 9")&&d.body.includes("hqtwo : q 2 = 9+5*carry q 3")&&d.body.includes("hqh3 : carry q (Q-3) = 1"));
  check("actual-carry-bit-bounds",d.body.includes("carry_bounded q Q hq.2.2.1 3")&&d.body.includes("carry_bounded v V hv.2.2.1 3"));
  check("same-v-low-quotient",d.body.includes("carry v 3 = (v 2+carry v 2)/10"));
  check("same-v-reflected-quotient",d.body.includes("carry v (V-2) = (v 2+carry v (V-3))/10"));
  check("same-v-delayed-emission",d.body.includes("(v 1+carry v (V-2))%10")&&d.body.includes("rw [hvq 2 (by omega),hqtwo,hvone] at he2"));
  check("accepted-zero-scalar-reused",d.body.includes("growing_five_nine_third")&&by.growing_five_nine_third.whole===input.donors.find(x=>x.name==="growing_five_nine_third").whole);
  check("new-one-wrap-applied",d.body.includes("growing_four_thirteen_fourteen")&&d.body.includes("⟨hva0,hvtwo,hvc0,hvh2,hvh3⟩"));
  check("q-five-typed-collision",d.body.includes("have hi : Q-3 = 2")&&d.body.includes("have hbad : carry q 2 = 1")&&d.body.includes("hql2.symm.trans hbad"));
  check("q-six-typed-collision",d.body.includes("have hi : Q-3 = 3")&&d.body.includes("have hbad : carry q 3 = 1")&&d.body.includes("hbzero.symm.trans hbad"));
  check("v-five-typed-collision",d.body.includes("have hi : V-3 = 2")&&d.body.includes("have hbad : carry v 2 = 1")&&d.body.includes("hva0.symm.trans hbad"));
  check("v-six-typed-collision",d.body.includes("have hi : V-3 = 3")&&d.body.includes("have hbad : carry v 3 = 1")&&d.body.includes("hvc0.symm.trans hbad"));
  check("four-explicit-zero-one-contradictions",count(d.body,"have hfalse : (0 : Nat) = 1")===4&&count(d.body,"cases hfalse")===4);
  const as=input.assembly;
  check("complete-assembly",as.preamble+as.donor_names.map(n=>input.donors.find(d=>d.name===n).whole).join("")+as.new_scalar+as.public_source+as.footer===s);
  const ad=input.scalar_adaptation;let fw=ad.before,unique=true;
  for(const f of ad.patches){unique=unique&&count(fw,f.before)===1;fw=fw.replace(f.before,f.after);}
  check("new-wrap-five-forward-frames",ad.patches.length===5&&unique&&fw===ad.after&&fw===by.growing_four_thirteen_fourteen.whole);
  let inv=ad.after;unique=true;for(const f of [...ad.patches].reverse()){unique=unique&&count(inv,f.after)===1;inv=inv.replace(f.after,f.before);}
  check("new-wrap-complete-inverse",unique&&inv===ad.before&&ad.before===by.growing_five_nine_third.whole);
  check("new-wrap-frame-pins",same(hash(ad.before),ad.before_pin)&&same(hash(ad.after),ad.after_pin));
  const diag=input.scalar_diagnostic;
  check("only-new-wrap-diagnostic-once",diag.execution_count===1&&diag.result.executions===1&&diag.result.assignments===304&&diag.result.antecedents===1&&diag.result.failures===0&&diag.result.old_scalar_diagnostics_reexecuted===false);
  check("new-wrap-program-pin",same(hash(diag.program),diag.program_pin));
  check("bounded-claim-readback",input.claim.readback.exact===true&&input.claim.readback.id===8086959716&&input.claim.addition.includes("R126 separately owns"));
  check("authorship-disclosed",input.participation.author==="R134 / verification_access"&&input.participation.independent_source_review===false);
  check("review-native-pending",input.limitations.native_acceptance===false&&input.limitations.independent_source_review===false);
  check("no-original-binary-intake-ref-old-census",["original_endpoint_calls","binary_reads","validator_or_intake_invocations","ref_actions"].every(k=>input.limitations[k]===0)&&input.limitations.old_scalar_diagnostics_reexecuted===false);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-r134-two-eleven-nine-author-checks-v1",status:failed.length?"STATIC_FAIL":"STATIC_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.id),native_execution:false,scalar_diagnostic_reexecuted:false};
}
