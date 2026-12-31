return (function checkHigh(input,H){
 const checks=[];const test=(name,ok)=>checks.push({name,pass:!!ok});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const normalize=s=>s.replace(/\s+/g," ").trim();const count=(s,q)=>s.split(q).length-1;
 const f=input.files,e=input.expected,s=f.source.body,full=f.full.body,imp=f.imported.body,foundation=f.foundation.body,parent=f.repairedParentSource.body;
 const p=JSON.parse(f.selectedPlan.body),oldP=JSON.parse(f.plan.body),pp=JSON.parse(f.repairedParentPlan.body),oldPP=JSON.parse(f.parentPlan.body);
 const ct=JSON.parse(f.selectedContracts.body),oldCt=JSON.parse(f.contracts.body),target=p.targets[0],pm="P196.Direct196Overflow.BSavedSevenPathEighthObstructions";
 const name=e.namespace+"."+e.theorem;
 function header(body,n){const mark="theorem "+n;const a=body.indexOf(mark);if(a<0)return null;const end=body.indexOf(":=",a+mark.length);return body.slice(a+mark.length,end).trim();}
 for(const [n,v] of Object.entries(f))test("complete input identity "+n,eq(H.pin(v.body),v.pin));
 test("target selected source",eq(target.source,f.source.pin));
 test("target selected full audit",eq(target.audit,f.full.pin));
 test("target selected imported audit",eq(target.imported_audit,f.imported.pin));
 test("selected external contract pin",eq(input.selection.contracts,f.selectedContracts.pin));
 test("selected plan pin",eq(input.selection.plan,f.selectedPlan.pin));
 test("full literal theorem header",header(s,e.theorem)===e.header);
 test("external contract literal header",ct.public[0].header===e.header);
 test("plan literal theorem header",target.contracts[0].header===e.header);
 const actualArgs=[...e.header.matchAll(/\(([^():]*?)\s*:\s*[^()]*\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 test("independent sixteen argument parse",eq(actualArgs,e.args)&&actualArgs.length===16);
 test("contract arguments preserve all sixteen",ct.public[0].arguments===e.args.join(" "));
 test("plan arguments preserve all sixteen",target.contracts[0].arguments===e.args.join(" "));
 const fullExpected="import "+e.module+"\nopen Direct196Overflow.BSavedSevenPathEighthObstructions\nset_option autoImplicit false\nexample "+e.header+" :=\n  "+name+" "+e.args.join(" ")+"\n#print axioms "+name+"\n";
 test("entire full audit literal construction",full===fullExpected);
 const impExpected="import "+e.module+"\n#check "+name+"\n#print axioms "+name+"\n";
 test("entire imported audit literal construction",imp===impExpected);
 test("single public theorem",eq([...s.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]),[e.theorem]));
 test("no new public predicate",!/^(?:def|abbrev|structure|class)\s/m.test(s));
 test("only three new private helpers",eq([...s.matchAll(/^private theorem\s+(\S+)/gm)].map(x=>x[1]),e.helper_headers.map(x=>x[0])));
 for(const [n,h] of e.helper_headers)test("complete private header "+n,header(s,n)===h);
 test("no proof escape or unsupported bare tactic",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s));
 test("explicit autoImplicit false",s.includes("set_option autoImplicit false"));
 test("correct public namespace",s.includes("namespace "+e.namespace+"\n")&&s.endsWith("end "+e.namespace+"\n"));
 test("source one axiom event",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[e.theorem]));
 test("imported check and axiom events",imp.split("\n").filter(x=>x.startsWith("#")).length===2);
 test("full one axiom event",full.split("\n").filter(x=>x.startsWith("#")).length===1);
 test("event contract 1/0/2/1",eq(ct.events,[1,0,2,1])&&eq(target.source_stage_query_contract,[1,0,2,1]));
 test("one query exact full name",eq(target.query_names,[name]));
 test("source imports exact",eq([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),target.imports));
 test("private reuse actual module",s.includes("let supplier := `"+pm));
 test("private reuse actual namespace",s.includes("let space := `Direct196Overflow.BSavedSevenPathEighthObstructions"));
 test("private reuse ordinary name operation",s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 test("private reuse only room helper",eq([...s.matchAll(/reuseSavedPath\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]),["room_eight","room_eight","room_eight"]));
 test("no copied room helper proof",!s.includes("private theorem room_eight"));
 test("selected contract private source",ct.private_reuse.source===f.repairedParentSource.pin.git_blob);
 const restoredCt=JSON.parse(f.selectedContracts.body);restoredCt.private_reuse.source=oldCt.private_reuse.source;
 test("exact contract one-field inverse",JSON.stringify(restoredCt,null,2)+"\n"===f.contracts.body);
 test("public contract unaffected by locator repair",eq(ct.public,oldCt.public)&&eq(ct.events,oldCt.events));
 test("private helper unchanged header",header(parent,"room_eight")===header(f.parentSource.body,"room_eight"));
 test("parent row definition exact",parent.includes("def SevenRow (n : Nat) (q : Nat → Nat) (w : List Nat) : Prop :=\n  7≤n ∧ Admissible n q ∧ wordPrefix q 7=w"));
 test("parent full physical map exact",parent.includes("def PhysicalStep (L M : Nat) (q r : Nat → Nat) : Prop :=\n  nextWidth q L=M ∧ ∀ i,i<M → nextColumns q L i=r i"));
 const admissible="def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)";
 test("full original admissibility predicate",foundation.includes(admissible));
 test("original carry recurrence",foundation.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
 for(const [n,h] of e.apis)test("original complete API "+n,header(foundation,n)===h);
 test("original namespace for outer-small",foundation.lastIndexOf("namespace NormalizationBridge",foundation.indexOf("theorem outer_small_no_overflow"))>=0);
 test("original namespace for outer-large",foundation.lastIndexOf("namespace OverflowNormalizationNine",foundation.indexOf("theorem outer_large_overflow"))>=0);
 test("wordPrefix original definition",f.actualPrefix.body.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 test("segment definition supports literal getD",f.actualPrefix.body.includes("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat\n  | 0 => []\n  | n + 1 => q start :: segment q (start + 1) n"));
 const extracts=[["d",6,7,"D"],...[2,9,2,16,2,6,3].map((v,i)=>["a",i,v,"A"]),...[1,4,11,7,11,2,11].map((v,i)=>["b",i,v,"B"]),["c",0,10,"C"],["c",5,1,"C"],["c",6,9,"C"]];
 for(const [v,i,value,row] of extracts){
   test("exact coefficient "+v+i,s.includes("have "+v+i+" : q"+row+" "+i+"="+value+" :="));
   test("same row extraction "+v+i,s.includes("congrArg (fun xs : List Nat => xs.getD "+i+" 0) row"+row+".2.2"));
 }
 for(const row of ["A","B","C"]){
   test("same room helper "+row,s.includes("have room"+row+" : 8≤n"+row+" := reuseSavedPath[room_eight] q"+row+" n"+row+" row"+row+".1 row"+row+".2.1"));
   test("no new public room eight "+row,!e.header.includes("8≤n"+row));
 }
 const sourceAssertions=[
 ["reflected recurrence same generic row","(folded_carry_transition q n i inside ad.2.2.2.1).2"],
 ["reflected next bit correct index","carry_bounded q n ad.2.2.1 (n-1-i)"],
 ["NG current coefficient bounded","ad.2.2.1 7 (by omega)"],
 ["NG reflected next bit index","carry_bounded q n ad.2.2.1 (n-1-7)"],
 ["NG reflected recurrence at seven","(folded_carry_transition q n 7 (by omega) ad.2.2.2.1).2"],
 ["NG original emission at seven","folded_emission_no_overflow q n 7 (by omega) ad.2.2.2.1 zero"],
 ["G low five bound","carry_bounded q n ad.2.2.1 5 (by omega)"],
 ["G low six recurrence","change (q 5+carry q 5)/10=0"],
 ["G far six bound","carry_bounded q n ad.2.2.1 (n-6)"],
 ["G far seven bound","carry_bounded q n ad.2.2.1 (n-7)"],
 ["G reverse index","have index6 : n-1-6=n-7 := by omega"],
 ["G delay five exact expression","have delay5 : extended q n (n-6)=(1+carry q (n-6))%10"],
 ["G delay five exact supplier","folded_delay_update q n 5 (by omega) ad.2.2.2.1"],
 ["G image six supplier","folded_emission_overflow q n 6 (by omega) one"],
 ["G far six forced","have far6 : carry q (n-6)=1 := by omega"],
 ["G reflected six supplier","(folded_carry_transition q n 6 (by omega) ad.2.2.2.1).2"],
 ["G far seven forced","have far7 : carry q (n-7)=1 := by omega"],
 ["G delay six zero","have delay6 : extended q n (n-7)=0"],
 ["G delay six supplier","folded_delay_update q n 6 (by omega) ad.2.2.2.1"],
 ["G image seven supplier","folded_emission_overflow q n 7 (by omega) one"],
 ["A mode exact","outer_small_no_overflow qA nA rowA.2.1 (by rw [a0]; omega)"],
 ["B mode exact","outer_small_no_overflow qB nB rowB.2.1 (by rw [b0]; omega)"],
 ["C mode exact","OverflowNormalizationNine.outer_large_overflow qC nC rowC.2.1"],
 ["A low six full prefix","by simp [carry,a0,a1,a2,a3,a4,a5]"],
 ["B low six full prefix","by simp [carry,b0,b1,b2,b3,b4,b5]"],
 ["B low seven recurrence","change (qB 6+carry qB 6)/10=1"],
 ["A image same D six","(stepA.2 6 (by have := rowD.1; omega)).trans d6"],
 ["B image same A six","(stepB.2 6 (by omega)).trans a6"],
 ["C image same B six","(stepC.2 6 (by omega)).trans b6"],
 ["A far seven same row","have aFar7 : carry qA (nA-7)=1"],
 ["A lower same row","reflected_one_lower qA nA 7 rowA.2.1 (by omega) aFar7"],
 ["B far seven same row","have bFar7 : carry qB (nB-7)=1"],
 ["B lower full guards","nongrowing_double_one_lower qB nB roomB rowB.2.1 bZero bLow7 bFar7"],
 ["B to A eighth ownership","(by rw [stepB.2 7 (by omega)]; exact aValue7)"],
 ["C upper full guards","growing_one_nine_eleven_upper qC nC roomC rowC.2.1 cOne c5 c6 cImage6"],
 ["C to B eighth ownership","rw [stepC.2 7 (by omega)] at cUpper"]
 ];
 for(const [n,q] of sourceAssertions)test(n,s.includes(q));
 const expectedGraph={...pp.graph,[e.module]:["Lean",pm]};
 test("whole graph derived from parent",eq(p.graph,expectedGraph));
 test("target complete node shape",target.module===e.module&&target.full_theorem_count===1&&target.predicate_bodies===0);
 test("literal three original providers",eq(p.providers,pp.providers)&&eq(pp.providers,oldPP.providers));
 const sourceFor={"P196.Agent104P620Witness.ActualPrefix":f.actualPrefix,"P196.Foundations.LychrelDigitSums":f.foundation,"P196.Agent104P620Witness.PrefixInverse":f.prefixInverse};
 for(const [mod,row] of Object.entries(p.providers)){
   test("whole provider row "+mod,eq(row,pp.providers[mod]));
   for(const k of ["bytes","sha256","git_blob"])test("provider source "+mod+" "+k,row.source[k]===sourceFor[mod].pin[k]);
   test("provider authority preserved "+mod,row.authority.pin.git_blob==="fc84d0afd73ebcc4eeb968f53b0d395433916e0f");
 }
 test("exact pending row equals repaired target",eq(p.pending_providers[pm],pp.targets[0]));
 test("exact parent plan binding",eq(p.parents.saved_physical_plan,f.repairedParentPlan.pin));
 const restorePlan=JSON.parse(f.selectedPlan.body);restorePlan.pending_providers[pm].source=oldP.pending_providers[pm].source;restorePlan.parents.saved_physical_plan=oldP.parents.saved_physical_plan;
 test("exact selected plan two-binding inverse",JSON.stringify(restorePlan,null,2)+"\n"===f.plan.body);
 test("provider pending target counts",p.provider_count===3&&p.pending_provider_count===1&&p.target_count===1&&p.node_count===5);
 test("standard Lean and Std roots",eq(p.standard_roots,["Lean","Std"]));
 let edges=0;const roots=new Set(p.standard_roots),order=new Map(p.topological_order.map((x,i)=>[x,i]));
 for(const [mod,deps] of Object.entries(p.graph))for(const d of deps)if(!roots.has(d)){edges++;test("topological edge "+d+" -> "+mod,order.has(d)&&order.get(d)<order.get(mod));}
 test("four project edges",edges===4&&p.project_import_edges===4);
 const reached=new Set();function visit(n){if(roots.has(n)||reached.has(n))return;reached.add(n);for(const d of p.graph[n]||[])visit(d);}visit(e.module);
 test("all five nodes reachable",reached.size===5&&p.reachable_node_count===5&&[...reached].every(x=>order.has(x)));
 const bodyMap={...Object.fromEntries(Object.entries(sourceFor).map(([n,v])=>[n,v.body])),[pm]:parent,[e.module]:s};
 for(const [mod,body] of Object.entries(bodyMap)){
   const imports=[...body.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
   test("full source imports "+mod,eq(imports,p.graph[mod]));
 }
 test("target no object",target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED");
 test("pending parent no object",p.pending_providers[pm].object===null&&p.pending_providers[pm].status==="SOURCE_ONLY_UNCOMPILED");
 test("failed original kept separately",pp.measured_repair.original_source.git_blob===f.parentSource.pin.git_blob&&pp.measured_repair.original_source_status==="CONSUMED_ACTUAL_COMPILE_FAILURE_NO_OBJECT_ADMITTED");
 test("narrow parent repair peer closed",JSON.parse(f.RepairReport.body).review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&JSON.parse(f.RepairReport.body).failures===0);
 const cache=JSON.parse(f.cacheBinding.body);
 test("two cached blocks only",cache.blocks.length===2);
 e.blocks.forEach((rows,i)=>{test("cached literal block "+i,eq(cache.blocks[i].rows,rows));test("cached three edges "+i,cache.blocks[i].edges===3);});
 test("three existing raw row records",cache.complete_cached_raw_rows.length===3);
 const wanted=[{word:e.blocks[0][0],all:[e.blocks[0][1]]},{word:e.blocks[0][1],all:[e.blocks[0][2]]},{word:e.blocks[0][2],all:[e.blocks[0][3],e.blocks[1][3]]}];
 wanted.forEach((w,i)=>{const r=cache.complete_cached_raw_rows[i].row;test("cached raw word "+i,eq(r.word,w.word));test("cached raw successor list "+i,eq(r.all,w.all));});
 test("cache explicitly computational only",cache.qualification.includes("not an exact-inverse Lean certificate"));
 test("no cached inverse or DP replay",cache.inverse_evaluations===0&&cache.dp_replays===0);
 test("target caller no clock or occurrence premise",!/\b(?:Canonical|orbit|actual196|clock|time)\b/.test(e.header));
 test("zero source native actions",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.inverse_evaluations===0);
 return {schema:"p196-high-carry-short-block-independent-result-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_COMPARISONS":"SOURCE_API_COMPARISON_FINDINGS",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,selected:input.selection,execution:{pure_text_pin_graph_comparisons:true,lean:0,python:0,scalar_case_replays:0,inverse_evaluations:0,provider_replays:0,object_acquisitions:0,artifact_acquisitions:0,ref_actions:0}};
});
