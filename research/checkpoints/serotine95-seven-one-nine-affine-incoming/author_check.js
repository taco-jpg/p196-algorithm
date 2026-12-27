function checkSevenOneNine(I,H,L) {
  const checks=[];
  const check=(name,ok,detail)=>{checks.push({name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const source=I.source,audit=I.audit,ds=L.declarations(source),pub=ds.filter(x=>!x.private),ax=L.auditExamples(audit);
  check("source_pin",same(H(source),I.source_pin));
  check("audit_pin",same(H(audit),I.audit_pin));
  check("actual_source_parent",I.actual_source.parents.length===1&&I.actual_source.parents[0].sha===I.parent);
  check("actual_source_tree",I.actual_source.tree.sha===I.actual_tree);
  check("exact_two_source_additions",I.actual_delta.changes.length===2&&I.actual_delta.changes.every(x=>!x.old&&x.current&&x.path.startsWith(I.prefix+"/sources/")));
  for(const [p,s]of Object.entries(I.source_files))check("actual_blob:"+p,I.actual_delta.changes.some(x=>x.path===p&&x.current.sha===H(s).git_blob));
  check("two_imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual"]));
  check("exact_namespace",same([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[I.module]));
  check("exact_namespace_end",same([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[I.module]));
  check("single_public_endpoint",pub.length===1&&pub[0].name===I.endpoint);
  check("all_twelve_declarations",ds.length===12);
  check("one_complete_audit",ax.length===1&&ax[0].raw_type===pub[0].raw_type);
  const args=["k","W","a","d","ha","hcanon","h0","h1","h2"];
  check("exact_nine_caller_arguments",same(L.explicitArguments(pub[0].raw_type),args));
  check("exact_audit_application",ax[0].body.trim()===I.module+"."+I.endpoint+"\n    "+args.join(" "));
  check("single_source_axiom_command",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[I.module+"."+I.endpoint]));
  check("single_audit_axiom_command",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[I.module+"."+I.endpoint]));
  check("no_holes_or_added_axioms",!/(?<![A-Za-z0-9_])(?:sorry|admit|axiom|unsafe|native_decide)(?![A-Za-z0-9_])/.test(source+audit));
  check("no_resource_overrides",!/^set_option (?:maxRecDepth|maxHeartbeats|debug\.|trace\.)/m.test(source+audit));
  check("strict_local_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  check("current_source_uncompiled",I.native_status==="UNCOMPILED");
  for(const donor of I.donors){
    check("donor_complete_pin:"+donor.name,same(H(donor.source),donor.source_pin));
    check("acceptance_complete_pin:"+donor.name,same(H(donor.acceptance),donor.acceptance_pin));
    const saved=JSON.parse(donor.acceptance);
    const accepted=saved.accepted.filter(x=>x.module===donor.module);
    check("one_accepted_donor:"+donor.name,accepted.length===1);
    if(accepted.length===1){
      const r=accepted[0];
      check("accepted_donor_source:"+donor.name,r.source_bytes===donor.source_pin.bytes&&r.source_sha256===donor.source_pin.sha256);
      check("three_accepted_donor_stages:"+donor.name,r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS"));
      check("donor_saved_acceptance_valid:"+donor.name,saved.checks_failed===0&&saved.transcript_valid&&saved.verified_accepted_modules.includes(donor.module));
      check("donor_allowed_axioms:"+donor.name,Object.values(r.observed_axioms).every(xs=>xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
    }
    const old=L.declarations(donor.source);
    for(const n of donor.reused)check("literal_reuse:"+n,ds.find(x=>x.name===n)?.whole===old.find(x=>x.name===n)?.whole);
  }
  check("nine_literal_reuses",I.donors.reduce((n,d)=>n+d.reused.length,0)===9);
  const third=ds.find(x=>x.name==="ng_one_one_nine_five")?.body||"";
  check("accepted_nine_arm_called",third.includes("ng_five_nine_third x l h 1"));
  check("both_affine_arms_retained",third.includes("a = 0 ∨ a = 1")&&third.includes("rcases hacase with ha0 | ha1"));
  const type=pub[0].raw_type;
  for(const term of [
    "5 ≤ W ∧ 3 ≤ k","L = W","Canonical (orbit 196 (k-1)) r L",
    "Admissible L (columnSum r L)","nextWidth (columnSum r L) L = W",
    "(∀ i, i < W →","nextColumns (columnSum r L) L i = columnSum d W i",
    "carry (columnSum r L) L = 0","columnSum r L 0 = 3",
    "columnSum r L 1 = 10","columnSum r L 2 = 14+2*a",
    "carry (columnSum r L) 0 = 0","carry (columnSum r L) 1 = 0",
    "carry (columnSum r L) 2 = 1","carry (columnSum r L) 3 = 1",
    "carry (columnSum r L) (L-1) = 1","carry (columnSum r L) (L-2) = 1",
    "carry (columnSum r L) (L-3) = a","(L = 5 → a = 1)","(L = 6 → a = 1)"
  ])check("full_contract:"+term,type.includes(term));
  const failed=checks.filter(x=>x.status!=="PASS");
  return {schema:"p196-seven-one-nine-source-author-checks-v1",status:failed.length?"FAILED":"STATIC_SOURCE_CHECKS_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,source_commit:I.actual_source.sha,source_pin:H(source),audit_pin:H(audit),full_public_type:pub[0].raw_type,full_type_bytes:H(pub[0].raw_type).bytes,caller_arguments:args,native_status:"UNCOMPILED",native_calls:0,accepted_proof_reexecution:0,scalar_census_calls:0,original196_status:"UNDECIDED"};
}
