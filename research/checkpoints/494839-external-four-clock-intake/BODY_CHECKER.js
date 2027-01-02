function checkFrontierFourClockBodyPacket(I,H) {
 const checks=[],findings=[],ck=(label,ok)=>{checks.push({label,ok:!!ok});if(!ok)findings.push({label});},eq=(a,b)=>H.equal(a,b);
 const compact=s=>s.replace(/\s+/g,"");
 for(const [k,w] of Object.entries(I.documents))ck("Whole immutable "+k,eq(H.textPin(w.raw),w.pin));
 const P=JSON.parse(I.documents.packet.raw),V=JSON.parse(I.documents.driver_inverse.raw);
 const names=[["FourColumn",["physical_four_columns"]],["FourPhysical",["original_four_growth_last_no_outer_return","packed_outer_digits_return"]],["FourClock",["scalar_four_growth_last_impossible","scalar_legal_four_return_impossible"]]];
 ck("Exactly three source-only original modules",P.modules.length===3&&P.modules.every(m=>m.status==="SOURCE_ONLY_UNCOMPILED"));
 ck("Exactly five audit-only edits",V.changed_driver_audit_lines===5&&V.source_changes===0&&V.theorem_statement_changes===0);
 let examples=0,audits=0;
 for(let j=0;j<3;j++){
  const [name,publicNames]=names[j],m=P.modules.find(m=>m.name===name),w=I.subjects[j],r=V.rows.find(r=>r.module===w.module),s=w.source.raw,d=w.driver.raw,o=w.original_driver.raw;
  for(const k of ["source","driver","original_driver"])ck(name+" whole "+k,eq(H.textPin(w[k].raw),w[k].pin));
  ck(name+" literal author source",s===m.source&&w.source.pin.git_blob===m.source_pin);
  ck(name+" literal author driver history",o===m.driver&&w.original_driver.pin.git_blob===m.driver_pin);
  ck(name+" current exact driver inverse subject",eq(r.source,w.source.pin)&&eq(r.before,w.original_driver.pin)&&eq(r.after,w.driver.pin));
  let forward=o;
  for(const e of [...r.edits].sort((a,b)=>b.offset-a.offset)){ck(name+" exact original audit edit "+e.offset,forward.slice(e.offset,e.offset+e.before.length)===e.before);forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);}
  ck(name+" complete forward driver inverse",forward===d);
  let reverse=d;
  for(const e of r.edits){ck(name+" unique qualified audit inverse "+e.offset,reverse.split(e.after).length===2);reverse=reverse.replace(e.after,e.before);}
  ck(name+" complete reverse driver inverse",reverse===o);
  ck(name+" every non-audit driver byte literal",o.replace(/^#print axioms.*$/gm,"")===d.replace(/^#print axioms.*$/gm,""));
  const driverExamples=[...d.matchAll(/^example\b/gm)].map(q=>d.slice(q.index+7,d.indexOf(":=",q.index)).trim());
  const mainExamples=j===0?driverExamples.slice(2):driverExamples;
  examples+=driverExamples.length;
  ck(name+" exact theorem example count",mainExamples.length===publicNames.length);
  for(let k=0;k<publicNames.length;k++){
   const n=publicNames[k],q=new RegExp("^theorem "+n+"\\b","m").exec(s),end=s.indexOf(" := by",q.index),head=s.slice(q.index+("theorem "+n).length,end).trim();
   ck(name+" full bound theorem type "+n,compact(head)===compact(mainExamples[k]));
  }
  const sourceAudits=[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(q=>q[1]);
  const driverAudits=[...d.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(q=>q[1]);
  audits+=driverAudits.length;
  ck(name+" exact source audit names",eq(sourceAudits,publicNames));
  ck(name+" exact qualified driver audit names",eq(driverAudits,publicNames.map(n=>w.module+"."+n)));
  ck(name+" sole own driver import",eq([...d.matchAll(/^import\s+([^\s]+)/gm)].map(q=>q[1]),[w.module]));
  ck(name+" no proof placeholders or native decision tactic",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(s+d));
 }
 ck("All seven driver examples retained",examples===7);
 ck("Five complete theorem audits retained",audits===5);
 const C=I.subjects[0].source.raw,F=I.subjects[1].source.raw,K=I.subjects[2].source.raw;
 ck("Cell retains both emitted digits and both carries",C.includes("⟨(a+b+l)%10,(a+b+h)%10,(a+b+l)/10,(a+b+h)/10⟩"));
 ck("FourColumn keeps four phase carry masks and actual delayed high digit",C.includes("⟨pack (L 0 i) (L 1 i) (L 2 i) (L 3 i),")&&C.includes("pack (H 0 i) (H 1 i) (H 2 i) (H 3 i),B 0 i⟩"));
 ck("FourColumn growth high return uses next physical index",C.includes("⟨A 0 i,B 0 (i+1),L 3 (i+1),H 3 i⟩"));
 ck("FourColumn keeps six transitions and seventh carry boundary",C.includes("(hl : ∀ t i, t<4 → i≤6 → L t i≤1)")&&C.includes("(hh : ∀ t i, t<4 → i≤6 → H t i≤1)")&&C.includes("(hg : ∀ i, i<6 →"));
 ck("FourColumn finite certificate is an unexecuted ordinary decide proof",C.includes("private theorem certificate_closed :")&&C.includes("(v,r.2+1) ∈ certificate := by decide")&&C.includes("∀ r ∈ certificate, r.2≤5 := by decide"));
 ck("FourPhysical binds original forward and reverse carry positions",F.includes("(carry (columnSum e W) (W-(i+1)))")&&F.includes("carry (columnSum e W) (W-i)⟩"));
 ck("FourPhysical retains actual numeric step and full canonical widths",F.includes("(hc4 : Canonical (n 4) (e 4) (W+1))")&&F.includes("(hs : ∀ t, t<4 → n (t+1)=Lychrel196.step (n t))"));
 ck("FourPhysical retains individual returned digits through index six",F.includes("(hr : ∀ i, i≤6 → e 4 i=e 0 i ∧ e 4 (W-i)=e 0 (W-1-i))"));
 ck("FourPhysical uses canonical width uniqueness in both overflow directions",F.includes("canonical_next_no_overflow")&&F.includes("canonical_next_overflow")&&F.includes("decimalLength_of_canonical")&&F.includes("value_injective"));
 ck("FourPhysical opens the canonical-length namespace",F.includes("open DecimalDigits FoldedDecimal DecimalQuantitativeMass"));
 ck("FourPhysical transports the growing high index explicitly",F.includes("have hidx : W-1-i=W-(i+1) := by omega")&&F.includes("have hret2 := (hr (i+1) (by omega)).2"));
 ck("Packed digit return retains both lower bounds and exact outer cut",F.includes("(hL : 7≤L) (hL' : 7≤L') (hi : i≤6)"));
 ck("FourClock lifts the same caps at middle lengths seven and eight",K.includes("let M : Nat → Nat := fun t => if t=4 then 8 else 7")&&K.includes("scalarPackedDigits S (M t) (x t) (y t) (d t)"));
 ck("FourClock retains canonical cap bounds from every legal edge",K.includes("obtain ⟨ha,hylo,hyhi,_,_,_,hd0,_,_,_,_,_⟩ := ht"));
 ck("FourClock transports actual packed step at each of four clocks",K.includes("rw [scalar_packed_step S (M t) _ _ _ _ _ _ _ hS (h t),hM t ht]"));
 ck("FourClock rotates through actual cap endpoint equalities",K.includes("(hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0)")&&K.includes("simpa only [show (3:Nat)+1=4 by decide,hx,hy,hd] using ha"));
 ck("FourClock uses the existing exact short-return budget",K.includes("scalar_legal_short_return_budget S 4 x y d g")&&K.includes("have hsum : g 0+g 1+g 2+g 3=1"));
 ck("FourClock covers all four unique-growth rotations",K.includes("shifted_impossible S 1")&&K.includes("shifted_impossible S 2")&&K.includes("shifted_impossible S 3")&&K.includes("scalar_four_growth_last_impossible S x y d g"));
 ck("Literal Cell and cell imported support types",I.subjects[0].driver.raw.includes("example : Type := Cell\nexample : Nat → Nat → Nat → Nat → Cell := cell"));
 return {schema:"FRONTIER_FOUR_CLOCK_BOUNDED_BODY_TYPE_CHECKS_V1",comparisons:checks.length,checks,findings,examples,theorem_types:5,ordered_audits:audits,execution:{Lean:0,finite_grid:0,graph_enumeration:0,native:0,source_mutations:0,driver_mutations:0}};
}