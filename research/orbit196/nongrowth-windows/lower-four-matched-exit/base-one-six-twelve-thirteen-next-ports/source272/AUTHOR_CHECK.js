function verifySource272(input) {
 const U=(0,eval)(input.typeUtilities+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst,literalDeclaration})");
 const defs=U.makeDefinitions([input.admissibleDefinition,input.source242,input.source258,input.source260,input.source261,input.parent,input.source]);
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
 const eq=(a,b)=>JSON.stringify(U.canonicalAst(a))===JSON.stringify(U.canonicalAst(b));
 function decl(s,name){return U.literalDeclaration(s,name);}
 function body(s,name){const token="private theorem "+name,start=s.indexOf(token);if(start<0)throw Error("Missing helper "+name);const next=/\n(?:private theorem|def|theorem) /.exec(s.slice(start+1));if(!next)throw Error("Missing helper end "+name);return s.slice(start,start+1+next.index).trimEnd()+"\n";}
 const name="same_selected_base_one_six_twelve_thirteen_next_ports";
 const d=decl(input.source,name),literal=decl(input.audit,name+"_literal"),parent=decl(input.parent,"same_selected_base_one_fifteen_next_ports");
 const bs=U.binders(d.header),ls=U.binders(literal.header),ps=U.binders(parent.header);
 add("public.arity",bs.length===22&&ls.length===22&&ps.length===22,"Exact current original22 and complete literal22.");
 bs.forEach((b,i)=>{
  add("parent.input."+i,ps[i]&&b.name===ps[i].name&&eq(b.type,ps[i].type),"Entire parent input type and label retained.");
  add("literal.input."+i,ls[i]&&b.name===ls[i].name&&eq(U.expand(b.type,defs),ls[i].type),"Entire expanded current input type.");
 });
 const result=U.parseLean(d.result),expanded=U.expand(result,defs),literalResult=U.parseLean(literal.result);
 add("literal.complete.result",eq(expanded,literalResult),"Every current field and guard, using lexical quantifier alpha equivalence.");
 add("parent.whole.source.result",result.k==="op"&&result.op==="∧"&&eq(result.a,U.parseLean(parent.result)),"Entire current264 result is the first conjunct.");
 const parentLiteralNames=[...input.parentAudit.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 add("parent.literal.single",parentLiteralNames.length===1,"One complete parent literal endpoint.");
 add("parent.whole.literal.result",eq(U.expand(result.a,defs),U.parseLean(decl(input.parentAudit,parentLiteralNames[0]).result)),"Entire retained parent literal result.");
 let branch=result.b,guardCount=0;while(branch.k==="op"&&branch.op==="→"){guardCount++;branch=branch.b;}
 add("conclusion.guards",guardCount===6,"Six conclusion guards, including the Q12-or13 disjunction; no extra public premise.");
 const args=bs.map(x=>x.name);
 const proof=input.source.slice(input.source.indexOf(":= by",input.source.indexOf("theorem "+name))+5,input.source.indexOf("\n#check"));
 const literalProof=input.audit.slice(input.audit.indexOf(":= by",input.audit.indexOf("theorem "+name+"_literal"))+5,input.audit.indexOf("\n#check")).trim().split(/\s+/);
 add("literal.exact.application",JSON.stringify(literalProof)===JSON.stringify(["exact",name,...args]),"Exactly one public application, all22 arguments in order.");
 add("parent.call.once",(proof.match(/same_selected_base_one_fifteen_next_ports/g)||[]).length===1,"One current parent call.");
 add("parent.call.arguments",proof.includes("P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"),"All22 exact parent arguments.");
 add("phase.call.once",(proof.match(/same_matched_ancestor_phase_step/g)||[]).length===1,"One existing physical ancestor phase step.");
 add("smallness.call.once",(proof.match(/same_two_nongrowing_small_ports/g)||[]).length===1,"One existing258 residue-port call.");
 const phase=decl(input.phaseSource,"same_matched_ancestor_phase_step"),small=decl(input.source258,"same_two_nongrowing_small_ports");
 add("phase.exact.arity",U.binders(phase.header).length===11,"Existing phase11 telescope retained.");
 add("smallness.exact.arity",U.binders(small.header).length===8,"Existing residue8 telescope retained.");
 add("phase.same.arguments",proof.includes("P U W n 6\n    hP jRoom hGrowP hPU (by decide) matchedSix"),"Actual n, same P/U, matched6 and internally held room.");
 add("smallness.same.arguments",proof.includes("same_two_nongrowing_small_ports B N j hB jN hcB hcC (hsmall j jN)"),"Same actual B/N/j and existing global smallness.");
 add("smallness.incoming.one",proof.includes("ports.2.2 bLow"),"The required incoming B bit is derived, not assumed.");
 for(const [helper,copy] of Object.entries(input.helperCopies)){
  add("helper.current."+helper,body(input.source,helper)===copy,"Exact copied private helper; zero new credit.");
  const donor=helper==="low010_high101_scalar"?input.source223:input.parent;
  add("helper.origin."+helper,body(donor,helper)===copy,"Whole held donor body equals the copied helper.");
 }
 const p223=decl(input.source223,"same_triple_nine_low010_has_finite_first_exit");
 add("dedup.223.public.frame",p223.header.includes("TripleNineAlternatingFrame P U W L i"),"Actual223 public finite supplier has its own frame.");
 add("dedup.223.base.guard",input.source223.includes("(Matched P W i 0 ∨ Matched P W i 9)"),"Actual223 frame requires0/9; not substituted at Matched3.");
 add("dedup.no.223.public.call",!proof.includes("same_triple_nine")&&!input.source.includes("import OneEightLow111TripleNineFiniteRun"),"No finite223 theorem/import is invoked.");
 const patterns={
  "same.n":"let n := (((((finish+1)+1)+1)+1)+1)",
  "same.j":"let j := n+1",
  "current.row":"T n=13 ∧ R n=6 ∧",
  "current.reflected":"carry R (L-j)=Q n-12 ∧ B n=Q n-3",
  "next.same.match":"j+1<W ∧ Matched P W j (U j-6) ∧ 9≤U j ∧ U j≤14",
  "next.low010":"carry U j=0 ∧ carry T j=1 ∧ carry R j=0",
  "next.qB.ones":"carry Q j=1 ∧ carry B j=1",
  "next.bits":"a≤1 ∧ b≤1 ∧ c≤1 ∧ e≤1",
  "next.exact.B":"B j=(Q j+1)%10+(Q n+(Q j+e)/10)%10",
  "next.residue":"B j%5=0 ∨ B j%5=1 ∨ B j%5=4",
  "twelve.low100":"carry U (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0",
  "twelve.matched4":"Matched P W j 4 ∧ U j=10",
  "twelve.matched5":"Matched P W j 5 ∧ U j=11",
  "twelve.support4":"Q j=2 ∨ Q j=3 ∨ Q j=6 ∨ Q j=7 ∨ Q j=8",
  "twelve.support5":"Q j=10 ∨ Q j=11 ∨ Q j=12 ∨ Q j=15 ∨ Q j=16 ∨ Q j=17",
  "thirteen.nine.pin":"Q j=9 → e=1 ∧ B j=4",
  "thirteen.matched3":"Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9",
  "thirteen.matched6":"Matched P W j 6 ∧ U j=12",
  "thirteen.matched7":"Matched P W j 7 ∧ U j=13",
  "thirteen.matched8":"Matched P W j 8 ∧ U j=14",
  "thirteen.support6":"Q j=0 ∨ Q j=1 ∨ Q j=2 ∨ Q j=5 ∨ Q j=9",
  "thirteen.support7":"Q j=6 ∨ Q j=7 ∨ Q j=9 ∨ Q j=10 ∨ Q j=11",
  "thirteen.upper14":"a=0 ∧ T j=8 ∧ R j=17+b ∧ (Q j=14 ∨ Q j=15 ∨ Q j=16)",
  "thirteen.nine14":"a=1 ∧ b=0 ∧ c=1 ∧ T j=9 ∧ R j=9 ∧ Q j=9",
  "room.internal":"room_after_nonhead P W j hP jRoom hP0 notHead",
  "admissible.qualified":"NormalizationBridge.admissible_next Q L hQ",
  "same.parent.retained":"refine ⟨parent,?_⟩",
  "same.current.phase":"have matchedSix : Matched P W n 6",
  "same.next.phase":"have matchedJ : Matched P W j (U j-6)",
  "q.row.alias":"change B j=(Q j+carry Q j)%10+(Q n+carry Q (L-j))%10 at row",
  "q.reflected.actual":"carry Q (L-j)=(Q j+e)/10",
  "q.previous.actual":"previous_q_low_one (Q n) qCases",
  "B.previous.actual":"previous_B_low_one (B n) previousB.2"
 };
 for(const [id,text] of Object.entries(patterns))add(id,input.source.includes(text),"Exact current source structure.");
 add("public.no.omega",!/\bomega\b/.test(proof),"No broad-context public arithmetic tactic.");
 add("no.new.finite.induction",!/\binduction\b|\bstrongRecOn\b/.test(input.source),"No new finite-existence proof.");
 add("imports.exact",JSON.stringify(input.source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111BaseOneFifteenNextPortsCore"]),"Sole existing parent import.");
 add("strict.settings",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000"].every(x=>input.source.includes(x)),"Strict current source settings.");
 const executable=input.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no.proof.placeholder",!/\bsorry\b|\badmit\b|\bnative_decide\b|\baxiom\b|\bby_contra\b|\brepeat\b/.test(executable),"No placeholder, new axiom, unsupported tactic or reserved repeat binder.");
 add("source.queries",(input.source.match(/^#(?:check|print axioms) /gm)||[]).length===2,"One source check and one axiom query.");
 add("audit.queries",(input.audit.match(/^#(?:check|print axioms) /gm)||[]).length===2,"One complete literal check and one axiom query.");
 const used=new Set();bs.forEach(x=>U.expand(x.type,defs,used));U.expand(result,defs,used);
 add("literal.complete.expansion",[...used].every(x=>!new RegExp("\\b"+x+"\\b").test(literal.header+"\n"+literal.result)),"All reached project Prop definitions expanded.");
 add("scalar.focused.scope",input.scalar.visited===608&&input.scalar.physical===80&&input.scalar.compatible===48,"New bounded necessary-row check; no history claim.");
 add("scalar.focused.pass",input.scalar.checks.every(x=>x.pass),"Six retained focused observations; not rerun by this comparator.");
 return{schema:"source272-author-current-comparisons-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),rows,public_inputs:22,literal_inputs:22,queries:{source:2,audit:2},expanded_definitions:[...used].sort(),source_only:true,native_execution:0,old_suite_execution:0};
}