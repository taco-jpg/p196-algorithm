function checkSaturatedInverseCellsBody(I,H){
 const C=[],test=(name,ok)=>C.push({name,ok:!!ok}),eq=(a,b)=>H.equal(a,b),norm=s=>s.replace(/\s+/g," ").trim();
 const W=JSON.parse(I.work.raw),s=I.source.raw,d=I.driver.raw,N="P196.OriginalMotifSaturatedInverseCells";
 for(const [k,w]of Object.entries(I))test(k+" whole identity",eq(H.textPin(w.raw),w.pin));
 test("WORK source identity",eq(W.source,I.source.pin));
 test("WORK driver identity",eq(W.driver,I.driver.pin));
 test("WORK complete source literal",W.full_source_utf8===s);
 test("WORK complete driver literal",W.full_driver_utf8===d);
 test("Std only import",eq([...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),["Std"]));
 test("driver imports exact subject",d.includes("import "+N+"\n"));
 const ds=H.contractDeclarations(s);
 test("four declarations",ds.length===4&&W.declarations===4);
 test("three public declarations",ds.filter(x=>!x.private).length===3);
 test("three full type rows",W.public_types.length===3&&W.public_type_count===3);
 test("three complete examples",[...d.matchAll(/^example\b/gm)].length===3);
 for(const a of ds){
   test(a.name+" whole source extent",s.slice(a.source_start_utf16,a.source_end_utf16)===a.full_declaration);
   test(a.name+" complete header",a.full_declaration.startsWith(a.full_header));
 }
 for(const t of W.public_types){
   test(t.name+" literal source header",s.includes(t.complete_header+" :="));
   test(t.name+" complete quantified type",norm(H.typeFromHeader(t.complete_header,t.name))===norm(t.complete_type));
   test(t.name+" literal imported type",d.includes("example : "+t.complete_type+" :=\n  @"+N+"."+t.name));
 }
 const sa=[...s.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),da=[...d.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 test("three exact source audits",eq(sa,W.public_types.map(x=>x.name)));
 test("three qualified driver audits",eq(da,W.public_types.map(x=>N+"."+x.name)));
 test("no proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(H.maskLean(s)));
 const get=n=>ds.find(x=>x.name===n).full_declaration, p=get("inverse_pair_arithmetic"),tail=get("inverse_family_tail"),outer=get("inverse_family_outer_contradiction");
 test("private arithmetic all digit bounds",["(ha0 : a0 ≤ 9)","(hb0 : b0 ≤ 9)","(ha1 : a1 ≤ 9)","(hb1 : b1 ≤ 9)","(ha2 : a2 ≤ 9)"].every(t=>p.includes(t)));
 test("private arithmetic all bit bounds",["(hk : k ≤ 1)","(hl0 : l0 ≤ 1)","(hl1 : l1 ≤ 1)","(hu : u ≤ 1)"].every(t=>p.includes(t)));
 test("private arithmetic four exact equations",["a1 + 10*k = a0+b0+l0","b1 + 10*h0 = a0+b0+k","a2 + 10*u = a1+b1+l1","D + 10*h1 = a1+b1+(1-k)"].every(t=>p.includes(t)));
 test("stored digit condition retained",p.includes("(hD : D+u = 4+2*k)"));
 test("six arithmetic conclusions retained",p.includes("a0+b0 = 1+11*k+5*u ∧")&&p.includes("a1+b1 = 3+3*k+9*u ∧")&&p.includes("l0+u = 1 ∧ h0 = k ∧ h1 = u ∧")&&p.includes("a2+u = 3+3*k+l1"));
 test("no high-bit bound silently supplied",!p.includes("(hh0")&&!p.includes("(hh1"));
 test("tail uses actual family inlet fields",tail.includes("rcases hf r with ⟨hle,hhe,hho,hD⟩"));
 test("next carry reserve uses both digit bounds",tail.includes("have hab := ha (2*(r+1))")&&tail.includes("have hbb := hb (2*(r+1))"));
 test("forced carry exact next index",tail.includes("li (2*(r+1)+1)+k = 1"));
 test("all output carry streams shifted by two",tail.includes("InverseFamily k (fun t => lo (t+2)) (fun t => ho (t+2))"));
 test("stored output digit shifted to fourth index",tail.includes("(fun r => b (2*r+4))"));
 test("dependent scalar index equalities retained",tail.includes("congrArg a (by omega)")&&tail.includes("congrArg b (by omega)")&&tail.includes("rw [hai,hbi] at hq"));
 test("outer zero carry and leading one explicit",outer.includes("(hl : ∀ t, l t = 0)")&&outer.includes("(hD : ∀ r, D r = 1)"));
 test("outer contradiction uses same family",outer.includes("have h := hf 0"));
 test("no temporal-period assumption",!ds.find(x=>x.name==="inverse_family_tail").full_header.includes("period"));
 test("physical attachment remains pending",W.physical_obligations.includes("adapter")&&W.scope.includes("Outside fixed Native48"));
 return {schema:"P196_FRONTIER_SATURATED_INVERSE_CELLS_BODY_CHECKS_V1",comparisons:C.length,findings:C.filter(x=>!x.ok),checks:C,topics:[
 {name:"Exact inverse pair arithmetic",scope:"The four supplied decimal equations and stated digit/low-bit bounds imply all six displayed conclusions; high carries are constrained by the equations rather than assumed binary."},
 {name:"Next-block carry forcing",scope:"The adjacent even input sum and both next digit bounds force the next odd inner low carry to complement k."},
 {name:"Complete temporal shift",scope:"The resulting low/high streams use t+2 and the stored high digit is b(2r+4), with explicit arithmetic transports at both dependent indices."},
 {name:"Uniform family preservation",scope:"The same k is retained for every r; no temporal period or inverse uniqueness premise appears."},
 {name:"Outer boundary contradiction",scope:"Zero low carry and stored leading digit one are explicit caller hypotheses; neither is inferred from the local equations alone."},
 {name:"Full type and scope fidelity",scope:"All three complete driver types and ordered audits match the four-declaration source. Physical-column attachment and native verification remain separate."}
 ],execution:{compiler:0,source:0,imported_driver:0,graph_enumeration:0,native:0,original_endpoint:0,ref_mutations:0}};
}