
function runWzeroAuthorChecks(I) {
  const H=new Function(I.hash_library)(), P=new Function(I.lean_contract_parser)();
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,detail});}
  function eq(id,a,b){check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
  function pin(id,s,p){eq(id,H.pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
  const plan=JSON.parse(I.plan), targets=Object.fromEntries(I.targets.map(x=>[x.key,x]));
  const refs=Object.fromEntries(I.references.map(x=>[x.key,x.content]));
  const rows={...plan.providers,...plan.pending_providers,...Object.fromEntries(plan.targets.map(r=>[r.module,r]))};
  const imports=s=>Array.from(s.matchAll(/^import\s+(\S+)/gm),m=>m[1]);
  const prints=s=>Array.from(s.matchAll(/^#print axioms\s+(\S+)/gm),m=>m[1]);
  for(const c of I.configs){
    const T=targets[c.key], row=rows[c.module];
    pin(c.key+".source_pin",T.source,row.source);
    pin(c.key+".full_pin",T.full,row.audit);
    pin(c.key+".imported_pin",T.imported,row.imported_audit);
    eq(c.key+".imports",imports(T.source),row.imports);
    eq(c.key+".full_import",[c.module],imports(T.full));
    eq(c.key+".separate_import",[c.module],imports(T.imported));
    const ex=P.examples(T.full);
    eq(c.key+".full_example_count",ex.length,1+c.defs.length);
    eq(c.key+".whole_theorem_signature",ex[0].split(":=")[0].trim(),P.signature(T.source,c.thm));
    check(c.key+".exact_application",ex[0].endsWith("_root_."+c.ns+"."+c.thm+" "+c.args));
    for(let j=0;j<c.defs.length;j++){
      const [name,bind,args]=c.defs[j],body=P.body(P.decl(T.source,"def",name));
      const expected=bind+" :\n    _root_."+c.ns+"."+name+" "+args+" ↔\n  "+body+" := by rfl";
      eq(c.key+"."+name+".literal_audit",ex[j+1],expected);
    }
    const endpoints=[c.ns+"."+c.thm,...c.defs.map(d=>c.ns+"."+d[0])];
    eq(c.key+".source_axiom_prints",prints(T.source),endpoints);
    eq(c.key+".full_axiom_prints",prints(T.full),endpoints);
    eq(c.key+".imported_axiom_prints",prints(T.imported),endpoints);
    eq(c.key+".native_status",row.status,"SOURCE_ONLY_UNCOMPILED");
    eq(c.key+".no_object",row.object,null);
    check(c.key+".no_new_axiom_or_escape",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(T.source));
    check(c.key+".strict_options",T.source.includes("set_option autoImplicit false")&&T.source.includes("set_option Elab.async false"));
  }
  for(const ref of I.references){
    pin("reference."+ref.module,ref.content,ref.pin);
    eq("reference_plan_source."+ref.module,ref.pin.git_blob,rows[ref.module].source.git_blob);
    eq("reference_imports."+ref.module,imports(ref.content),rows[ref.module].imports);
  }

const body=(s,n)=>P.body(P.decl(s,"def",n));
const core=targets.core.source,actual=targets.actual.source,caller=targets.caller.source;
const oldCore=refs["old24.core"],oldActual=refs["old24.actual"],oldCaller=refs["old24.caller"];
const oldW=body(oldCore,"ThirteenFiveNineFifteenSelectedSevenAt"),newW=body(core,"ThirteenFiveNineFifteenEightZeroAt"),mark="      (w : Nat → Nat) (W a k : Nat),";
const wo=oldW.indexOf(mark)+mark.length,wn=newW.indexOf(mark)+mark.length;
eq("W.outer_literal",oldW.slice(0,wo),newW.slice(0,wn));
const parts=P.splitAnd(newW.slice(wn).trim());
eq("W.two_inner_conjuncts",parts.length,2);
eq("W.old24_whole_body",P.stripParens(parts[0]),oldW.slice(wo).trim());
eq("W.new_guard_exact",P.norm(parts[1]),P.norm("(u=0 → (columnSum w W 5=8 ∨ columnSum w W 5=17) → columnSum w W 6=0 → False)"));
eq("X.body_exact_inverse",body(core,"FourNineFifteenFiveElevenEightZeroAt").replace("ThirteenFiveNineFifteenEightZeroAt","ThirteenFiveNineFifteenSelectedSevenAt"),body(oldCore,"FourNineFifteenFiveElevenSelectedSevenAt"));
const aNew=body(actual,"LateEightZeroSelectedAt"),aOld=body(oldActual,"LateSelectedSevenPrefixesAt"),cut=aNew.indexOf("((4≤columnSum d n 4 ∧ columnSum d n 4≤9)");
eq("actual.whole_old_inverse",aNew.slice(cut).replace("_root_.Direct196Overflow.BCase100EightZeroSelectedReturn.FourNineFifteenFiveElevenEightZeroAt","_root_.Direct196Overflow.BCase100SelectedSevenPrefixReturn.FourNineFifteenFiveElevenSelectedSevenAt"),aOld);
eq("actual.extra_port_exact",P.norm(aNew.slice(0,cut)),P.norm("(columnSum d n 4=13 → columnSum d n 5=14 → columnSum d n 6=4 ∨ columnSum d n 6=13 ∨ columnSum d n 6=18) ∧"));
const cNew=body(caller,"FifteenElevenFiveNineEightZeroFutureAt"),cOld=body(oldCaller,"FifteenElevenFiveNineSelectedSevenFutureAt"),cm="  ∃ (r : Nat → Nat) (R b : Nat),";
const co=cOld.indexOf(cm)+cm.length,cn=cNew.indexOf(cm)+cm.length;
eq("caller.outer_literal",cNew.slice(0,cn),cOld.slice(0,co));
const cp=P.splitAnd(cNew.slice(cn).trim());
eq("caller.two_conjuncts",cp.length,2);eq("caller.whole_old24_inner",P.stripParens(cp[0]),cOld.slice(co).trim());
check("caller.old109_guard",cp[1].includes("109≤t-2 →")&&cp[1].includes("LateEightZeroSelectedAt (t-2) K e"));
eq("caller.no_new_public_premise",P.signature(caller,I.configs[2].thm).replace("FifteenElevenFiveNineEightZeroFutureAt","FifteenElevenFiveNineSelectedSevenFutureAt"),P.signature(oldCaller,"actual_fifteen_eleven_five_nine_selected_seven_future"));
const proof=(s,n)=>{const d=P.decl(s,"theorem",n);return d.slice(d.indexOf(":= by")+6);};
const pc=proof(core,I.configs[0].thm),pa=proof(actual,I.configs[1].thm),pf=proof(caller,I.configs[2].thm);
const has=(tag,s,arr)=>arr.forEach((x,j)=>check(tag+"."+j,s.includes(x),x));
has("core.same_witness",pc,["r,M,u,f,wholeXBody,earlier","y,K,z,R,w,W,a,k,retainedEarlierBody","retainedEarlierBody.1.1.1","have widthR : R=W+1","have widthK : K=W+1","have widthM : M=W+1","have widthN : n=W+2","wFifth sixthCase seventhZero dFifth f72 f47 f22 zeroD5","retainedEarlierBody,selectedEightZero","wholeXBody,selectedEarlier"]);
has("core.same_maps",pc,["(by simpa only [widthR] using f60)","(by simpa only [widthK,widthR] using f35)","(by simpa only [widthK,widthM] using f10)","(by simpa only [widthM,widthN] using mapsD)","(by simpa only [widthN] using far5)"]);
has("core.exhaustive_x_cases",pc,["columnSum x n 6≤5 ∨ columnSum x n 6=6 ∨","columnSum x n 6=7","fifteenLow ?_ (by omega) low (by omega)","fifteenMiddle ?_ (atSix six)","fifteenSeven ?_ (atSeven seven)"]);
check("core.a_and_k_free",!parts[1].includes("a=")&&!parts[1].includes("k="));
has("actual.canonical_join",pa,["prior.1.1.1.1.1","Canonical (orbit 196 (t-4)) r4 n","(SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2","rw [digits i fit,digits (n-1-i) (by omega)]","(mapsV i fit).trans (columnsSame i fit).symm","sameFive.trans headU5","simpa only [e0,h0] using farX5"]);
has("actual.seven_same_maps",pa,["J (columnSum x J) (columnSum w J) (columnSum v R) (columnSum r4 n)","(columnSum r3 n) (columnSum r2 n) (columnSum r1 n) (columnSum d n)","(by simpa only [←widthNJ,←widthRJ] using mapsV4)","(by simpa only [←widthNJ] using maps4)","(by simpa only [←widthNJ] using maps3)","(by simpa only [←widthNJ] using maps2)","(by simpa only [←widthNJ] using maps1)"]);
has("actual.same_history_refinement",pa,["(t-7) J x selectedFar5 banFifteenLow banFifteenMiddle banFifteenSeven originalHistory","x,e,wholeXBody,selectedHistory","xHead xEighth wFive headV5 head4Five head3 head2 head1 selectedPort seventhPort"]);
check("actual.supplied_history_no_reselection",!pa.includes(".actual_sixteen_eight_four_zero_selected_seven_prefixes")&&!pa.includes("previous_sixteen"));
has("caller.same_E_D",pf,["r,R,b,wholeOldBody","have oldThirteenBody := wholeOldBody.1","have oldSelectedHistory := wholeOldBody.2","r,R,b,wholeOldBody,?_","have roomSeven : 7≤K := by omega","have bZero : b=0 := by omega","have zeroE4 : carry (columnSum r R) 4=0 := lowE4.trans bZero","d3 thirteen fourteen lowD4 zeroE4","(by simpa only [widthN] using selectedF)","(oldSelectedHistory e K canK roomK widthK nextK mapsK oneK headK lateK)"]);
eq("caller.old_theorem_once",(pf.match(/\.actual_fifteen_eleven_five_nine_selected_seven_future\b/g)||[]).length,1);
eq("caller.new_port_once",(pf.match(/\.physical_selected_fourteen_seventh_port\b/g)||[]).length,1);
check("caller.corrected_closed_goal_tactic",pf.includes("rw [d3,lowD3] <;> decide"));
const projection=[
["Selected24:fiveCases","FiveCaseLowBranchAt","RestrictedLowBranchSeventhAt"],
["Selected24:restricted","RestrictedLowBranchSeventhAt","LowBranchSeventhAt"],
["Selected24:seventh","LowBranchSeventhAt","ExactLowBranchFifthsAt"],
["Selected24:exactFifth","ExactLowBranchFifthsAt","LowBranchFifthsAt"],
["Selected24:lowFifth","LowBranchFifthsAt","SixteenEightFourZeroEarlierAt"]];
for(const[key,name,first]of projection)check("projection."+name,body(refs[key],name).startsWith(first+" t n d ∧"));
function argNames(signature){const out=[];let depth=0,start=-1;for(let i=0;i<signature.length;i++){const c=signature[i];if("({".includes(c)){if(depth===0)start=i;depth++;}else if(")}".includes(c)){depth--;if(depth===0&&start>=0){const group=signature.slice(start+1,i),k=group.indexOf(":");if(k>=0)out.push(...group.slice(0,k).trim().split(/\s+/));start=-1;}}else if(depth===0&&c===":")break;}return out;}
const calls=[
["wzero.physical","physical_eight_zero_ninth_forces_x_fifteen",29,pc],
["Selected24:futureLowSelected","selected_thirteen_port_x_fifteen_low_seventh_impossible",42,pa],
["Selected24:future157Selected","selected_thirteen_port_x_fifteen_seven_impossible",40,pa],
["middle.middlePhysical","selected_ports_x_fifteen_six_seventh_impossible",41,pa],
["middle.portPhysical","physical_selected_fourteen_seventh_port",18,pf]];
for(const[key,name,count,s]of calls){eq("api.full_argument_count."+name,argNames(P.signature(refs[key],name)).length,count);eq("api.single_call."+name,(s.match(new RegExp("\\."+name+"\\b","g"))??[]).length,1);}

const parentScalar=refs["wzero.scalar"],parentPhysical=refs["wzero.physical"];
eq("parent.scalar_argument_count",argNames(P.signature(parentScalar,"eight_zero_ninth_scalar_forces_x_fifteen")).length,82);
for(const a of I.parent_audits)pin("parent.audit."+a.path,a.content,a.pin);
const pFull=I.parent_audits.find(x=>x.path.includes("Physical.full")).content,sFull=I.parent_audits.find(x=>x.path.includes("Scalar.full")).content;
eq("parent.physical_full_type",P.examples(pFull)[0].split(":=")[0].trim(),P.signature(parentPhysical,"physical_eight_zero_ninth_forces_x_fifteen"));
eq("parent.scalar_full_type",P.examples(sFull)[0].split(":=")[0].trim(),P.signature(parentScalar,"eight_zero_ninth_scalar_forces_x_fifteen"));
has("parent.actual_private_api",parentPhysical,[String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn",String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission","Lean.mkPrivateNameCore supplier name"]);
check("parent.donor_private_header",refs.ten.includes("private theorem growing_emission"));
has("parent.growing_four_cells",parentPhysical,["eightZeroNinthGrowingEmission w W 5 aw","eightZeroNinthGrowingEmission w W 6 aw","eightZeroNinthGrowingEmission w W 7 aw","eightZeroNinthGrowingEmission w W 8 aw"]);
has("parent.flat_ninth_cells",parentPhysical,["folded_emission_no_overflow z (W+1) 8","rw [mz 8 (by omega),zLow8] at zy9","folded_emission_no_overflow y (W+1) 7","rw [my 7 (by omega),yLow7] at yd8","folded_carry_transition y (W+1) 8"]);
has("parent.ninth_reverse",parentPhysical,["carry w (W-8)=(w 8+carry w (W-9))/10","carry z (W+1-8)=(z 8+carry z (W+1-9))/10","carry y (W+1-8)=(y 8+carry y (W+1-9))/10"]);
has("parent.scalar_wrapped_cases",parentScalar,["have zCases : zv=9 ∨ zv=10","by_cases zZero : zf8=0","have wEighth : w8=9 ∧ wf7=1 ∧ wf8=1","have zNinthBound : zn≤9","have zNinth : zn=9 ∧ zf9=1","have yNinth : yn=0","have dEighth : dv=3","have exactTen : xv=10"]);
check("parent.no_bit_or_width_loss",P.signature(parentPhysical,"physical_eight_zero_ninth_forces_x_fifteen").includes("(room : 9≤W)")&&!/\(a\b/.test(P.signature(parentPhysical,"physical_eight_zero_ninth_forces_x_fifteen")));
function terms(s){const a=[];let depth=0,start=-1;for(let i=0;i<s.length;i++){const c=s[i];if(start<0&&!/\s/.test(c))start=i;if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0&&start>=0){a.push(s.slice(start,i));start=-1;}}if(start>=0)a.push(s.slice(start));return a;}
const callAt=parentPhysical.indexOf("  exact _root_.Direct196Overflow.BCase100U0EightZeroNinthScalar.eight_zero_ninth_scalar_forces_x_fifteen");
const application=parentPhysical.slice(callAt).split("\n#print")[0].trim(),args=terms(application).slice(2);
const expectedArgs=[
"(w 5)","(w 6)","(w 7)","(w 8)","(z 5)","(z 6)","(z 7)","(z 8)",
"(y 5)","(y 6)","(y 7)","(y 8)","(d 5)","(d 6)","(d 7)","(x 5)","(x 6)","(x 7)",
"(carry w (W-6))","(carry w (W-7))","(carry w (W-8))","(carry w (W-9))",
"(carry z (W+1-6))","(carry z (W+1-7))","(carry z (W+1-8))","(carry z (W+1-9))",
"(carry y (W+1-6))","(carry y (W+1-7))","(carry y (W+1-8))","(carry y (W+1-9))",
"(carry d (W+1-6))","(carry d (W+1-7))","(carry d (W+1-8))","(carry x (W+2-6))","(carry x (W+2-7))",
"wSixth","wSeventh","wEighthBound","wf6bit","wf7bit","wf8bit","wf9bit","zf6bit","zf7bit","zf8bit","zf9bit","yf6bit","yf7bit","yf8bit","yf9bit","df6bit","df7bit","df8bit","xf6bit","xf7bit","wFar6","wFar7","wFar8","wz6","wz7","wz8","wz9","zy6","zy7","zy8","zy9","yd6","yd7","yd8","dx6","dx7","dx8","zFar6","zFar7","zFar8","yFar6","yFar7","yFar8","dFar6","dFar7","xFar6","xPort"];
eq("parent.all82_ordered_arguments",args,expectedArgs);
const additions=[];for(const a of [0,1])for(const six of [8,17])additions.push([a,0,six,0]);
eq("statement.four_heads_with_free_a",additions.length,4);
eq("statement.two_sixth_seventh_patterns",new Set(additions.map(x=>JSON.stringify(x.slice(2)))).size,2);
  eq("graph.node_count",Object.keys(rows).length,235);
  eq("graph.declared_nodes",plan.node_count,235);
  eq("graph.providers",Object.keys(plan.providers).length,161);
  eq("graph.qualified_objects",Object.values(plan.providers).filter(r=>r.object!==null&&r.object!==undefined).length,139);
  eq("graph.null_original_rows",Object.values(plan.providers).filter(r=>r.object===null||r.object===undefined).length,22);
  eq("graph.pending",Object.keys(plan.pending_providers).length,71);
  eq("graph.targets",plan.targets.length,3);
  const priorRows={},locations={};
  for(const parent of I.parent_plans){
    pin("parent_plan."+parent.key,parent.raw,parent.pin);
    const q=JSON.parse(parent.raw),pr=q.providers??q.accepted_providers??{};
    const pt=q.targets??(q.target?[q.target]:[]);
    const pp=q.pending_providers??{};
    for(const [module,row]of Object.entries({...pr,...pp,...Object.fromEntries(pt.map(r=>[r.module,r]))})){
      eq("whole_parent_row."+parent.key+"."+module,rows[module],row);
      if(priorRows[module])eq("shared_parent_row."+module+"."+parent.key,priorRows[module],row);
      priorRows[module]=row;(locations[module]??=[]).push(parent.key);
    }
  }
  for(const [module,row]of Object.entries(plan.providers)){
    check("provider_origin."+module,!!locations[module]);
    eq("provider_no_promotion."+module,row,priorRows[module]);
  }
  for(const [module,row]of Object.entries(plan.pending_providers)){
    check("pending_origin."+module,!!locations[module]);
    eq("pending_literal."+module,row,priorRows[module]);
  }
  const graph=plan.graph,order=plan.topological_order,seen=new Set(order);
  eq("graph.order_count",order.length,235);eq("graph.order_unique",seen.size,235);
  const pos=Object.fromEntries(order.map((x,i)=>[x,i]));
  let edges=0;
  for(const [module,row]of Object.entries(rows)){
    const wanted=row.imports.filter(x=>x.startsWith("P196."));
    eq("graph.exact_import_edges."+module,[...graph[module]].sort(),[...row.imports].sort());
    for(const dep of wanted){check("graph.topological."+module+"->"+dep,dep in rows&&pos[dep]<pos[module]);edges++;}
    for(const dep of row.imports.filter(x=>!x.startsWith("P196.")))check("graph.standard_root."+module+"->"+dep,["Lean","Std"].includes(dep));
  }
  eq("graph.edges",edges,358);eq("graph.declared_edges",plan.project_import_edges,358);
  function closure(name){const s=new Set();function rec(x){if(s.has(x))return;s.add(x);for(const d of graph[x])if(d in rows)rec(d);}rec(name);return [...s].sort();}
  const expectedCounts=[178,219,235];
  I.configs.forEach((c,i)=>{const cl=closure(c.module);eq("graph.minimal_closure."+c.module,cl,[...plan.minimal_target_closures[c.module]].sort());eq("graph.minimal_count."+c.module,cl.length,expectedCounts[i]);});
  eq("graph.whole_final_reachable",closure(I.configs[2].module).length,235);
  eq("plan.no_metadata_variant",plan.metadata_variants,[]);
  const selectedBindings={
    "P196.Direct196Overflow.BSixteenEightFourZeroCallerThirteenPorts":"fa38e5fe21b04475dfdeb6036be53e7dc93d2cde",
    "P196.Direct196Overflow.SelectedThirteenSixthPortPhysical":"c1e12df4767da294f08cecb77aa855a8032658bd",
    "P196.Direct196Overflow.SelectedXSeventhSevenPhysical":"409d9fc2bb9e43736f72dfa834d563096b100b97",
    "P196.Direct196Overflow.SelectedXLowSeventhPhysical":"1229bae73c56f216ed15d0083f5b8818c7f8631a"};
  for(const [module,sha]of Object.entries(selectedBindings))eq("proof_readiness_selected."+module,rows[module].source.git_blob,sha);
  const failures=checks.filter(x=>!x.pass);
  return {schema:"wzero_same_history_author_check_result_v1",
    status:failures.length?"AUTHOR_CHECK_FINDING":"PASS_SOURCE_CONTRACT_CHECKS_NATIVE_NOT_RUN",
    passed:checks.length-failures.length,failed:failures.length,
    checks:checks.map(c=>c.pass?{id:c.id,pass:true}:c),failures,
    qualification:I.qualification,
    family_count:{new_sixth_seventh_patterns:2,new_literal_seven_heads:4,a_free:true,kind:"Statement bookkeeping only; the whole old selected24 body is retained; no inverse recomputation or occurrence claim"},
    native_actions:0,provider_replays:0,object_acquisitions:0,ref_actions:0};
}
return runWzeroAuthorChecks;
