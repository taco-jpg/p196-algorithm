function checkDelayedLiteral(input,fingerprint,makeTypeReader){
 const R=makeTypeReader(),checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),N=R.normalizer(input.definitions);
 const s=input.source,a=input.audit,name="same_selected_five_four_nine_delayed_start",d=R.declaration(s,name),lit=R.declaration(a,name+"_literal"),p=R.declaration(input.parent_source,"same_selected_five_four_nine_immediate_endpoint"),pl=R.declaration(input.parent_audit,"same_selected_five_four_nine_immediate_endpoint_literal");
 add("whole current source identity",same(fingerprint(s),input.source_pin));
 add("whole current full audit identity",same(fingerprint(a),input.audit_pin));
 add("original22 source arity",d.groups.length===22&&p.groups.length===22);
 add("complete22 literal arity",lit.groups.length===22&&pl.groups.length===22);
 for(let i=0;i<22;i++){
  add("source input "+i+" exact parent name/type",d.groups[i].name===p.groups[i].name&&same(N(d.groups[i].ast),N(p.groups[i].ast)));
  add("literal input "+i+" exact current name/type",d.groups[i].name===lit.groups[i].name&&same(N(d.groups[i].ast),N(lit.groups[i].ast)));
  add("literal input "+i+" preserves old literal bytes",lit.groups[i].name===pl.groups[i].name&&lit.groups[i].type===pl.groups[i].type);
 }
 add("current entire literal result",same(N(d.resultAst),N(lit.resultAst)));
 add("whole parent left conjunct",d.resultAst[1]==="∧"&&same(N(d.resultAst[2]),N(p.resultAst)));
 add("parent literal joins complete parent source",same(N(p.resultAst),N(pl.resultAst)));
 add("complete parent result is copied byte exact",lit.result.startsWith("("+pl.result+") ∧"));
 add("audit calls current theorem with all22 inputs",lit.body.includes("exact "+name)&&lit.body.includes(d.groups.map(g=>g.name).join(" ")));
 add("sole public source theorem",same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]));
 const q=t=>[...t.matchAll(/^#(?:check|print axioms) (.+)$/gm)].map(x=>x[1]);
 add("exact two source outputs",same(q(s),[name,name]));
 add("exact two audit outputs",same(q(a),[name+"_literal",name+"_literal"]));
 add("source only current parent plus PrivateName imports",same(s.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111LowerEightImmediateEndpointCore","import Lean.PrivateName"]));
 add("audit only current module import",same(a.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111LowerEightDelayedStartCore"]));
 add("same namespace and literal suffix",a.includes("namespace P196.Research.OneEightLow111LowerEightDelayedStart")&&lit.name===name+"_literal");
 add("33 complete templates available",Object.keys(input.definitions).length===33&&Object.values(input.definitions).every(x=>x.params&&x.ast));
 add("32 templates reached; UpperMismatch unused",input.reached.length===32&&Object.keys(input.definitions).filter(x=>!input.reached.includes(x)).join(",")==="UpperMismatch");
 for(const n of input.new_definitions){
  const x=R.defFrom(s,n);
  add(n+" complete current params",same(x.params,input.definitions[n].params));
  add(n+" complete current body AST",same(x.ast,input.definitions[n].ast));
 }
 add("no named Prop template remains in full literal result",!Object.keys(input.definitions).some(n=>new RegExp("\\b"+n+"\\b").test(lit.result)));
 const delay=R.declaration(s,"LowerEightDelayedStart").body;
 add("local whole immediate parent is conjunct",delay.includes("LowerEightImmediateEndpoint P U W L j ∧"));
 add("universal returnFinish without new public input",delay.includes("∀ returnFinish, j+1<returnFinish")&&!d.groups.some(x=>x.name==="returnFinish"));
 add("return room is an explicit conclusion guard",delay.includes("returnFinish+1<W"));
 add("same zero-R interval retained",delay.includes("(∀ s,j<s → s<returnFinish → R s=0)"));
 add("Q14 guard is conclusion only",delay.includes("Q j=14 →"));
 add("B incoming zero and C outgoing one retained",delay.includes("carry B (j+1)=0 ∧ carry C (j+2)=1"));
 add("Q1 exact B6/C12-or13 triple",delay.includes("Q (j+1)=1 ∧ B (j+1)=6 ∧ (C (j+1)=12 ∨ C (j+1)=13)"));
 add("Q2 exact B7/C14 and two-step return",delay.includes("Q (j+1)=2 ∧ B (j+1)=7 ∧ C (j+1)=14 ∧ returnFinish=j+2"));
 const finite=R.declaration(s,"ZeroNineLow100FirstExitWithDelayedStart").body;
 add("same selected finish interval fields",finite.includes("∃ finish,start≤finish ∧ finish+2<W"));
 add("same frame interval retained",finite.includes("∀ s,start≤s → s≤finish → ZeroNineLow100Frame P U W L s"));
 add("same edge interval retained",finite.includes("∀ s,start≤s → s<finish → ZeroNineLow100Edge P W s"));
 add("direct Lower8 branch unchanged in new dispatch",R.declaration(s,"FiveFourNineDelayedStart").body.includes("(LowerMismatch P W l ∧ U l=8 ∧ T l=18 ∧ R l=17 ∧\n      (Q l=14 ∨ Q l=15) ∧ a=1 ∧ b=1)"));
 for(const h of input.private_apis){
  const x=R.declaration(input.parent_source,h.name);
  add(h.macro+" exact parent private header",x.header===h.header&&x.header.startsWith("private theorem "));
  add(h.macro+" exact generated private-name module",s.includes('local macro "'+h.macro+'" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    `OneEightLow111LowerEightImmediateEndpointCore\n    `P196.Research.OneEightLow111LowerEightImmediateEndpoint.'+h.name+"))"));
 }
 const proof=R.declaration(s,"same_lower_eight_delayed_start").body,refine=R.declaration(s,"refine_same_zero_nine_finite_delayed_start").body;
 add("private carry/value inputs are transported internally",refine.includes("obtain ⟨bCarry,bValue⟩ := retained5")&&refine.includes("firstCarry firstValue jW qLowNext"));
 add("same finite witness is reused in refinement",refine.includes("⟨last,startLe,room,frames,edges,exit,?_⟩"));
 add("current public parent used once",(d.body.match(/same_selected_five_four_nine_immediate_endpoint/g)||[]).length===1);
 add("whole public parent retained as result",d.body.includes("refine ⟨whole,?_⟩"));
 add("initial B data derived from old public result",d.body.includes("obtain ⟨_bJ,_bK,_qLow,bCarry,bRow⟩ := bInfo"));
 add("same selected finite interval supplied",d.body.includes("⟨last,startLe,room,frames,edges,exit⟩ bCarry bNine"));
 add("physical first interior index exactly j+1",proof.includes("let k := j+1"));
 add("R zero at the actual interior index",proof.includes("have rZero : R k=0 := zeros k"));
 add("actual Q1-or2 derived from R row",proof.includes("have qRow : Q k=1+c")&&proof.includes("have qBounds : 1≤Q k ∧ Q k≤2"));
 add("actual growing Q-to-B row",proof.includes("have row := retained4 Q L j hQ kL hcQ"));
 add("actual C and D coupled flat rows",proof.includes("have cRow : C k=2*B k+beta")&&proof.includes("have dRow : D k=(C k+carry C k)%10+(C k+gamma)%10"));
 add("actual D-small at first interior",proof.includes("have small : D k≤9 := hsmall k kN"));
 add("two-step return uses the same interval zero",proof.includes("have nextZero := zeros (k+1)")&&proof.includes("have row := retained1 R L (k+1) hR nextL"));
 add("typed reflected carry alias in two-step proof",proof.includes("change c=(R (k+1)+carry R (L-((k+1)+1)))/10 at row"));
 add("no prohibited proof mechanism",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\b/m.test(R.strip(s)));
 add("no public omega",!/\bomega\b/.test(d.body));
 add("complete audit rebuild exact",input.rebuilt_audit===a);
 add("constructor role and pending status explicit",input.role==="LITERAL_CONSTRUCTION_NOT_INDEPENDENT_SOURCE_REVIEW"&&input.native_runs===0);
 return {schema:"p196-delayed-lower-eight-current-construction-comparisons-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,checks};
}
