function reviewClockOnePackaging(input,H,extract) {
  const checks=[];
  function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
  const subject=input.subject,stationary=input.stationary,moving=input.moving,prior=input.prior;
  for(const [name,r] of Object.entries({subject,stationary,moving,prior}))
    check(name+" full text identity",JSON.stringify(H.pin(r.text))===JSON.stringify(r.pin));
  const ds=extract(subject.text),ss=extract(stationary.text),ms=extract(moving.text),ps=extract(prior.text);
  check("three complete new declarations",ds.length===3);
  check("two public theorem declarations",ds.filter(d=>d.kind==="theorem").length===2);
  check("three exact declaration names",JSON.stringify(ds.map(d=>d.name))===JSON.stringify(["boundaryCompatible","edge_boundary_compatible","caps_boundary_compatible"]));
  check("two explicit original imports",JSON.stringify(subject.text.match(/^import .+$/gm))===JSON.stringify(["import P196.W20ScalarT240.MovingBoundaryCompatibility","import P196.W20ScalarT240.StationaryNineTail"]));
  check("JointChargeSupport opened explicitly",/^open JointChargeSupport$/m.test(subject.text));
  check("no forbidden proof shortcuts",!(/\b(sorry|admit|native_decide|unsafe)\b|^axiom /m.test(subject.text)));
  check("no new finite decision certificate",!subject.text.includes("decide +kernel"));
  check("same four resource and elaboration options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 2000000","set_option maxRecDepth 10000"].every(s=>subject.text.includes(s)));
  check("two exact axiom print commands",JSON.stringify(subject.text.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms edge_boundary_compatible","#print axioms caps_boundary_compatible"]));
  check("predicate gated only by clock one",ds[0].body.startsWith("if clock t=1 then"));
  check("physical low port retained",ds[0].body.includes("(norm q (leftLow t (cut t))).2"));
  check("exact last-cell and unequal/equal carry predicate",ds[0].body.includes("q.getD (q.length-1) 0=9 ∧")&&ds[0].body.includes("≠inward ∧ following=inward"));
  check("generic exact target depth",ds[1].type.includes("(highCarry u R (k-advance t))=true"));
  check("caps exact target depth",ds[2].type.includes("(highCarry (t+1) (rows.getD (t+1) []) (k-advance t))=true"));
  check("caps original nonwrap boundary",ds[2].type.includes("(ht : t+1<240)"));
  check("both source depth hypotheses retained",ds.slice(1).every(d=>d.type.includes("(hk0 : 0<k) (hkw : k≤width)")));
  check("no new global or late history premise",!ds.slice(1).some(d=>/h27|h36|h45|h49|h53|N12|Construction/.test(d.type)));
  check("moving branch invokes old full endpoint exactly once",(ds[1].body.match(/MovingBoundaryCompatibility\.edge_boundary_compatible/g)||[]).length===1);
  check("moving branch keeps actual rows and depth",ds[1].body.includes("width t u Q R he k hk0 hkw"));
  check("moving branch rewrites only exact gate and advance",ds[1].body.includes("rw [MovingBoundaryCompatibility.boundaryCompatible,if_pos gate] at prior")&&ds[1].body.includes("simpa only [hmove] using prior"));
  check("nonmoving branch establishes zero advance",ds[1].body.includes("have hdiv : t%4≠0")&&ds[1].body.includes("have hmove0 : advance t=0"));
  check("stationary branch uses same actual source length",ds[1].body.includes("have hkQ : k≤Q.length := by rw [hQlen]; exact hkw"));
  check("stationary branch uses retained actual crop theorem",ds[1].body.includes("(retainedLowTenth% getD_take_before) Q k (k-1) hkQ"));
  check("source low and high bits follow actual normalization",ds[1].body.includes("have lowBound : lowCarry t Q k≤1")&&ds[1].body.includes("have highBound : highCarry t Q k≤1"));
  for(const name of ["stationary_nine_tail_impossible","stationary_nine_tail_dual_impossible"]){
    const api=ss.find(d=>d.name===name);
    check(name+" full endpoint source retained",!!api);
    check(name+" same target depth",api.type.includes("(htarget : highCarry u Z d ="));
    check(name+" exact source call",(ds[1].body.match(new RegExp("StationaryNineTail\\."+name+"\\n","g"))||[]).length===1);
  }
  check("stationary call retains all actual indices",ds[1].body.split("width t u Q R k he hclock hmove0 hk0 hkw lastNine").length===3);
  check("clock-zero branch is unchanged true",ds[1].body.endsWith("simp only [boundaryCompatible,if_neg hclock]"));
  check("caps binds same actual edge without wrap",ds[2].body.includes("rw [Nat.mod_eq_of_lt ht] at edge")&&ds[2].body.includes("exact edge_boundary_compatible width t (t+1)"));
  const copied=["getD_at","low_carry_step","high_carry_step","norm_digit_at","reverse_norm_cons","reverse_norm_digit_at","high_carry_bound"];
  for(const name of copied)check("accepted private helper identity "+name,ss.find(d=>d.name===name).full===ms.find(d=>d.name===name).full);
  check("accepted stationary expected SHA",stationary.pin.sha256==="6435ddf1789342da61543c1c6c6e18630ee70f5ce62f90b4919402e9925c9298");
  const sr=input.imports.records.find(r=>r.module==="P196.W20ScalarT240.StationaryNineTail");
  check("stationary already in old original cone",!!sr);
  check("stationary original metadata source identity",sr.record.source_sha256===stationary.pin.sha256);
  const additions=[
    ...ps.filter(d=>["boundaryCompatible","edge_boundary_compatible"].includes(d.name)).map(d=>({source_module:"P196.W20ScalarT240.MovingBoundaryCompatibility",source:prior.pin,...d})),
    ...ss.filter(d=>!d.full.startsWith("private")).map(d=>({source_module:"P196.W20ScalarT240.StationaryNineTail",source:stationary.pin,...d}))
  ];
  check("four complete additional prior APIs",additions.length===4);
  return {checks,counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,subject_declarations:ds.length,public_theorems:2,axiom_prints:2,original_import_records:input.imports.records.length,prior_complete_APIs:input.api.complete_prior_APIs.length+additions.length},declarations:ds,additional_prior_APIs:additions,original_stationary_record:sr};
}