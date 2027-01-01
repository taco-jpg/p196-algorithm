function checkActualDescentBody(input,readText,identity){
const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),s=raw(input.source),d=raw(input.driver),P=doc(input.packet),D=P.declarations;
ok("whole source identity",eq(identity(s),input.source));ok("whole driver identity",eq(identity(d),input.driver));ok("packet whole source and driver",P.whole_source_utf8===s&&P.whole_driver_utf8===d);ok("exact two public declarations",D.length===2);
for(const x of D){ok(x.name+" full source extent",s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);ok(x.name+" exact header and body",x.full_declaration===x.header+" := by\n"+x.body||x.full_declaration.startsWith(x.header+" := by"));ok(x.name+" header identity",eq(identity(x.header),x.header_identity));ok(x.name+" declaration identity",eq(identity(x.full_declaration),x.declaration_identity));ok(x.name+" full imported example",d.slice(x.driver_start_utf16,x.driver_end_utf16)===x.full_imported_example);ok(x.name+" exact declaration application",x.full_imported_example.includes("exact N152CarrySeparation.CarrySwitchOriginalActualContactDescent."+x.name));}
ok("exact source imports",eq(s.split("\n").filter(l=>l.startsWith("import ")),["import P196.CarrySwitchOriginalActualContactApproach","import P196.CarrySwitchOriginalContactDescent"]));
ok("exact driver import",d.startsWith("import P196.CarrySwitchOriginalActualContactDescent\n"));
ok("same lexical opens",eq(s.split("\n").filter(l=>l.startsWith("open ")),d.split("\n").filter(l=>l.startsWith("open "))));
ok("same options",eq(s.split("\n").filter(l=>l.startsWith("set_option ")),d.split("\n").filter(l=>l.startsWith("set_option "))));
ok("exact source audit order",eq(s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),D.map(x=>x.name)));
ok("exact complete driver audit order",eq(d.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),D.map(x=>"N152CarrySeparation.CarrySwitchOriginalActualContactDescent."+x.name)));
ok("actual assumptions and positive full return retained",D.every(x=>x.header.includes("(hc : ActualProfile q L threshold c)")&&x.header.includes("(ha : FoldedDecimal.Admissible L q)")&&x.header.includes("(hp : 0<p)")&&x.header.includes("(hReturn : iterate profileSuccessor p c=c)")));
ok("no greatest-actual or low-support premise",D.every(x=>!x.header.includes("GreatestActual")&&!x.header.includes("hLow")));
ok("single profile selected before all future horizons",D[0].header.indexOf("∃ profile : Fin (contactRank c r) → Option Nat")<D[0].header.indexOf("∀ H T Q S K : Nat"));
ok("same full contact phase and coordinate constraints",D[0].header.includes("g<contactRank c r ∧ i<contactRank c r")&&D[0].header.includes("i≠g ∧ cycleStockShift c p i<0")&&D[0].header.includes("profile ⟨i,hi⟩=some v.toNat"));
ok("new candidate actual-profile qualification explicit",D[0].header.includes("N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ActualProfile\n        q L threshold (contactCandidate c r profile)"));
ok("positive strict rank conclusion retained",D[0].header.includes("0<candidateRank (contactCandidate c r profile)")&&D[0].header.includes("candidateRank (contactCandidate c r profile)<candidateRank c"));
ok("one n,t pair for backward ContactWindow and all forward rows",D[0].header.includes("∀ H T Q S K : Nat, ∃ n t : Nat,")&&D[0].header.includes("ContactWindow q L threshold c p i0 g r i v H Q n t")&&D[0].header.includes("K ((n+t)+j)"));
ok("ContactWindow is used definitionally from exact approach output",s.includes("intro H T Q\n    exact hCofinal H T Q"));
ok("generic candidate attachment consumes the same hWindows",s.includes("cofinal_contact_candidate q L threshold c p i0 g r i v hWindows"));
ok("generic rank bounds consume full-return and r≤p",s.includes("contact_rank_bounds c p r hReturn (by omega) profile\n    ⟨g,hgRank⟩ ⟨i,hiRank⟩ v.toNat"));
ok("positive/finite-tag hypotheses passed exactly",s.includes("(hPositiveTags ⟨g,hgRank⟩ hPositive) (hContactTag hiRank)"));
ok("forward adapter retains joint witness",s.includes("contact_candidate_forward_witnesses q L threshold ha\n    c p i0 g r i v profile hJoint"));
ok("least rank quantified over all actual profiles",D[1].header.includes("(hLeast : ∀ d : Candidate, ActualProfile q L threshold d →\n      candidateRank c≤candidateRank d)"));
ok("least-rank endpoint asserts signs only",D[1].header.endsWith("∀ i : Nat, 0≤cycleStockShift c p i"));
ok("negative case supplies exact smaller actual candidate",s.includes("have hMinimal := hLeast (contactCandidate c r profile) hActual")&&s.includes("c hc p hp hReturn i hNegative"));
ok("no infinite witness or cycle-return assumption added to new candidate",!D[0].header.includes("iterate profileSuccessor p (contactCandidate")&&!D[0].header.includes("∃ n : Nat, ∀"));
return {schema:"P196_ACTUAL_CONTACT_DESCENT_BODY_PEER_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,execution:"Saved text comparison only; no source, driver or native invocation."};
}
