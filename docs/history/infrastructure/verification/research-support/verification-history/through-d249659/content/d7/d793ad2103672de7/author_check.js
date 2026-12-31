
function runSelected24AuthorChecks(I) {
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
      const expected=bind+" :\n    _root_."+c.ns+"."+name+" "+args+" ↔\n  "+body+" := Iff.rfl";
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
  const oldCore=refs["U1peer:core"], oldThin=refs["U1peer:thin"];
  const oldW=body(oldCore,"ThirteenFiveNineFifteenSeventhAt");
  const newW=body(targets.core.source,"ThirteenFiveNineFifteenSelectedSevenAt");
  const mark="      (w : Nat → Nat) (W a k : Nat),";
  const cutOld=oldW.indexOf(mark)+mark.length,cutNew=newW.indexOf(mark)+mark.length;
  eq("same_W.outer_literal",oldW.slice(0,cutOld),newW.slice(0,cutNew));
  const oldInner=oldW.slice(cutOld).trim(),newInner=P.splitAnd(newW.slice(cutNew).trim());
  eq("same_W.inner_count",newInner.length,4);
  eq("same_W.entire_old_conjunct",P.stripParens(newInner[0]),oldInner);
  const additions=[
  "(u=0 → (columnSum w W 5=4 ∨ columnSum w W 5=13) → (columnSum w W 6=8 ∨ columnSum w W 6=17) → False)",
  "(u=0 → (columnSum w W 5=3 ∨ columnSum w W 5=12) → (columnSum w W 6=6 ∨ columnSum w W 6=15) → False)",
  "(u=0 → (columnSum w W 5=3 ∨ columnSum w W 5=12) → columnSum w W 6=5 → False)"];
  additions.forEach((a,j)=>eq("same_W.addition_"+j,P.norm(newInner[j+1]),P.norm(a)));
  const oldX=body(oldCore,"FourNineFifteenFiveElevenSeventhAt");
  const newX=body(targets.core.source,"FourNineFifteenFiveElevenSelectedSevenAt");
  eq("same_X.inverse",newX.replace("ThirteenFiveNineFifteenSelectedSevenAt","ThirteenFiveNineFifteenSeventhAt"),oldX);
  const oldLate=body(oldThin,"LateOneCaseSeventhThreeTwelveAt");
  const newLate=body(targets.actual.source,"LateSelectedSevenPrefixesAt");
  const oldQualified="_root_.Direct196Overflow.BCase100SeventhThreeTwelveReturn.FourNineFifteenFiveElevenSeventhAt";
  const newQualified="_root_.Direct196Overflow.BCase100SelectedSevenPrefixReturn.FourNineFifteenFiveElevenSelectedSevenAt";
  const oldTail=newLate.slice(newLate.indexOf("FiveCaseLowBranchAt t n d")).replace(newQualified,oldQualified);
  eq("same_late.original_body_inverse",oldTail,oldLate);
  const selectedPrefix=newLate.slice(0,newLate.indexOf("FiveCaseLowBranchAt t n d"));
  eq("same_late.selected_premises",P.norm(selectedPrefix),P.norm(
    "((4≤columnSum d n 4 ∧ columnSum d n 4≤9) ∨ (13≤columnSum d n 4 ∧ columnSum d n 4≤18)) ∧"+
    "(columnSum d n 4=9 → carry (columnSum d n) (n-5)=0) ∧"+
    "(columnSum d n 4=13 → columnSum d n 5=5 ∨ columnSum d n 5=14) ∧"));
  const oldCaller=body(refs["D13repair:source"],"FifteenElevenFiveNineSelectedThirteenFutureAt");
  const newCaller=body(targets.caller.source,"FifteenElevenFiveNineSelectedSevenFutureAt");
  const cm="  ∃ (r : Nat → Nat) (R b : Nat),",co=oldCaller.indexOf(cm)+cm.length,cn=newCaller.indexOf(cm)+cm.length;
  eq("same_F.outer_literal",oldCaller.slice(0,co),newCaller.slice(0,cn));
  const cparts=P.splitAnd(newCaller.slice(cn).trim());
  eq("same_E.conjunct_count",cparts.length,2);
  eq("same_E.entire_old_inner",P.stripParens(cparts[0]),oldCaller.slice(co).trim());
  const callerSignature=P.signature(targets.caller.source,I.configs[2].thm);
  const oldCallerSignature=P.signature(refs["D13repair:source"],"actual_fifteen_eleven_five_nine_selected_thirteen_future");
  eq("same_F.no_new_public_premise",callerSignature.replace("FifteenElevenFiveNineSelectedSevenFutureAt","FifteenElevenFiveNineSelectedThirteenFutureAt"),oldCallerSignature);
  check("same_D.visible_own_clock",cparts[1].includes("109≤t-2 →")&&cparts[1].includes("LateSelectedSevenPrefixesAt (t-2) K e"));

  const core=targets.core.source,actual=targets.actual.source,caller=targets.caller.source;
  const coreProof=P.decl(core,"theorem",I.configs[0].thm);
  const actualProof=P.decl(actual,"theorem",I.configs[1].thm);
  const callerProof=P.decl(caller,"theorem",I.configs[2].thm);
  const requiredCore=[
    "r,M,u,f,wholeXBody,earlier","y,K,z,R,w,W,a,k,retainedEarlierBody",
    "have earlierFields := retainedEarlierBody.1.1",
    "have widthR : R=W+1","have widthK : K=W+1","have widthM : M=W+1","have widthN : n=W+2",
    "wFifth sixthCase seventhCase dFifth f72 f47 f22 zeroD5",
    "retainedEarlierBody,selectedFourEight,selectedThreeSixFifteen,selectedThreeFive",
    "wholeXBody,selectedEarlier"];
  requiredCore.forEach((s,j)=>check("core_binding."+j,coreProof.includes(s),s));
  const bridgeCalls=[
    ["U0bridge:physical","physical_four_eight_forces_x_nine_fourteen_eight"],
    ["Selected24:bridge157","physical_three_six_fifteen_forces_x_fifteen_seven"],
    ["Selected24:bridgeLow","physical_three_five_forces_x_fifteen_low_seventh"]];
  const futureCalls=[
    ["Selected24:future9148","selected_caller_nine_fourteen_eight_impossible",41],
    ["Selected24:future157Selected","selected_thirteen_port_x_fifteen_seven_impossible",40],
    ["Selected24:futureLowSelected","selected_thirteen_port_x_fifteen_low_seventh_impossible",42]];
  function argNames(signature){
    const out=[];let depth=0,start=-1;
    for(let i=0;i<signature.length;i++){
      const c=signature[i];
      if("({".includes(c)){if(depth===0)start=i;depth++;}
      else if(")}".includes(c)){depth--;if(depth===0&&start>=0){const group=signature.slice(start+1,i);const k=group.indexOf(":");if(k>=0)out.push(...group.slice(0,k).trim().split(/\s+/));start=-1;}}
      else if(depth===0&&c===":")break;
    }return out;
  }
  for(const [key,name] of bridgeCalls){
    eq("bridge."+name+".arguments",argNames(P.signature(refs[key],name)).length,29);
    check("bridge."+name+".unique_consumer_call",(coreProof.match(new RegExp("\\."+name+"\\b","g"))??[]).length===1);
    check("bridge."+name+".same_map_order",coreProof.includes(
      "(by simpa only [widthR] using f60)\n        (by simpa only [widthK,widthR] using f35)\n        (by simpa only [widthK,widthM] using f10)\n        (by simpa only [widthM,widthN] using mapsD)"));
  }
  for(const [key,name,count] of futureCalls){
    eq("future."+name+".arguments",argNames(P.signature(refs[key],name)).length,count);
    check("future."+name+".unique_consumer_call",(actualProof.match(new RegExp("\\."+name+"\\b","g"))??[]).length===1);
  }
  const requiredActual=[
    "have base : SixteenEightFourZeroEarlierAt t n d := prior.1.1.1.1.1",
    "(SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2",
    "have can4' : Canonical (orbit 196 (t-4)) r4 n",
    "rw [digits i fit,digits (n-1-i) (by omega)]",
    "(mapsV i fit).trans (columnsSame i fit).symm",
    "sameFive.trans headU5",
    "have widthRJ : R=J+1","have widthNJ : n=J+2",
    "simpa only [e0,h0] using farX5",
    "J (columnSum x J) (columnSum w J) (columnSum v R) (columnSum r4 n)",
    "(columnSum r3 n) (columnSum r2 n) (columnSum r1 n) (columnSum d n)",
    "(by simpa only [←widthNJ,←widthRJ] using mapsV4)",
    "(by simpa only [←widthNJ] using maps4)",
    "(by simpa only [←widthNJ] using maps3)",
    "(by simpa only [←widthNJ] using maps2)",
    "(by simpa only [←widthNJ] using maps1)",
    "selected (by simpa only [←widthNJ] using neutral)",
    "xHead xEighth wFive headV5 head4Five head3 head2 head1 selectedPort",
    "xHead xLower xUpper xEighth wFive headV5 head4Five head3 head2 head1 selectedPort",
    "(t-7) J x selectedFar5 banNineFourteenEight banFifteenSeven banFifteenLow originalHistory",
    "x,e,wholeXBody,selectedHistory"];
  requiredActual.forEach((s,j)=>check("actual_binding."+j,actualProof.includes(s),s));
  check("actual_no_new_predecessor_selection",!actualProof.includes("previous_sixteen_eight_four_zero"));
  eq("actual_original_history_called_once",(actualProof.match(/\.actual_sixteen_eight_four_zero_late_seventh_three_twelve\b/g)??[]).length,1);
  const projection=[
    ["Selected24:fiveCases","FiveCaseLowBranchAt","RestrictedLowBranchSeventhAt"],
    ["Selected24:restricted","RestrictedLowBranchSeventhAt","LowBranchSeventhAt"],
    ["Selected24:seventh","LowBranchSeventhAt","ExactLowBranchFifthsAt"],
    ["Selected24:exactFifth","ExactLowBranchFifthsAt","LowBranchFifthsAt"],
    ["Selected24:lowFifth","LowBranchFifthsAt","SixteenEightFourZeroEarlierAt"]];
  for(const [key,name,first]of projection)check("projection."+name,body(refs[key],name).startsWith(first+" t n d ∧"));
  const unique=P.signature(refs["Selected24:canonical"],"canonical_unique");
  check("canonical_uniqueness_exact_api",unique.includes("L = W ∧ ∀ i, i < L → d i = e i")||P.norm(unique).includes("L=W∧∀i,i<L→di=ei"));
  for(const s of ["r,R,b,wholeOldBody","oldUniversal e K canK roomK widthK nextK mapsK oneK headK",
    "selectedThirteen e K canK roomK widthK nextK mapsK oneK headK thirteen",
    "(t-2) K e lateK canK headK domainK neutralK portK"]){
    check("caller_binding."+s,callerProof.includes(s));
  }
  eq("caller_original_called_once",(callerProof.match(/\.actual_fifteen_eleven_five_nine_selected_thirteen_future\b/g)??[]).length,1);
  const groups=[];
  for(const a of [0,1]){
    for(const six of [4,13])for(const seven of [8,17])groups.push([a,0,six,seven]);
    for(const six of [3,12])for(const seven of [6,15])groups.push([a,0,six,seven]);
    for(const six of [3,12])groups.push([a,0,six,5]);
  }
  for(const six of [7,16])for(const seven of [3,12])groups.push([1,1,six,seven]);
  eq("family_bookkeeping.unique_24",new Set(groups.map(JSON.stringify)).size,24);
  eq("family_bookkeeping.new_u0_20",groups.filter(x=>x[1]===0).length,20);
  eq("family_bookkeeping.retained_u1_4",groups.filter(x=>x[1]===1).length,4);
  check("no_new_ninth_family",!newW.includes("columnSum w W 6=14")&&!newW.includes("columnSum w W 6=0"));
  eq("authorship_comment_exact_inverse",I.authorship_comment_delta.selected.replace(
    I.authorship_comment_delta.replacement.after,I.authorship_comment_delta.replacement.before),
    I.authorship_comment_delta.original);

  eq("graph.node_count",Object.keys(rows).length,225);
  eq("graph.declared_nodes",plan.node_count,225);
  eq("graph.providers",Object.keys(plan.providers).length,161);
  eq("graph.qualified_objects",Object.values(plan.providers).filter(r=>r.object!==null&&r.object!==undefined).length,139);
  eq("graph.null_original_rows",Object.values(plan.providers).filter(r=>r.object===null||r.object===undefined).length,22);
  eq("graph.pending",Object.keys(plan.pending_providers).length,61);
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
  eq("graph.order_count",order.length,225);eq("graph.order_unique",seen.size,225);
  const pos=Object.fromEntries(order.map((x,i)=>[x,i]));
  let edges=0;
  for(const [module,row]of Object.entries(rows)){
    const wanted=row.imports.filter(x=>x.startsWith("P196."));
    eq("graph.exact_import_edges."+module,[...graph[module]].sort(),[...row.imports].sort());
    for(const dep of wanted){check("graph.topological."+module+"->"+dep,dep in rows&&pos[dep]<pos[module]);edges++;}
    for(const dep of row.imports.filter(x=>!x.startsWith("P196.")))check("graph.standard_root."+module+"->"+dep,["Lean","Std"].includes(dep));
  }
  eq("graph.edges",edges,343);eq("graph.declared_edges",plan.project_import_edges,343);
  function closure(name){const s=new Set();function rec(x){if(s.has(x))return;s.add(x);for(const d of graph[x])if(d in rows)rec(d);}rec(name);return [...s].sort();}
  const expectedCounts=[178,219,225];
  I.configs.forEach((c,i)=>{const cl=closure(c.module);eq("graph.minimal_closure."+c.module,cl,plan.minimal_target_closures[c.module]);eq("graph.minimal_count."+c.module,cl.length,expectedCounts[i]);});
  eq("graph.whole_final_reachable",closure(I.configs[2].module).length,225);
  eq("plan.no_metadata_variant",plan.metadata_variants,[]);
  const selectedBindings={
    "P196.Direct196Overflow.BSixteenEightFourZeroCallerThirteenPorts":"fa38e5fe21b04475dfdeb6036be53e7dc93d2cde",
    "P196.Direct196Overflow.SelectedThirteenSixthPortPhysical":"c1e12df4767da294f08cecb77aa855a8032658bd",
    "P196.Direct196Overflow.SelectedXSeventhSevenPhysical":"409d9fc2bb9e43736f72dfa834d563096b100b97",
    "P196.Direct196Overflow.SelectedXLowSeventhPhysical":"1229bae73c56f216ed15d0083f5b8818c7f8631a"};
  for(const [module,sha]of Object.entries(selectedBindings))eq("proof_readiness_selected."+module,rows[module].source.git_blob,sha);
  const failures=checks.filter(x=>!x.pass);
  return {schema:"selected24_author_check_result_v1",
    status:failures.length?"AUTHOR_CHECK_FINDING":"PASS_SOURCE_CONTRACT_CHECKS_NATIVE_NOT_RUN",
    passed:checks.length-failures.length,failed:failures.length,
    checks:checks.map(c=>c.pass?{id:c.id,pass:true}:c),failures,
    qualification:I.qualification,
    family_count:{new_u0:20,retained_u1:4,total:24,kind:"Statement bookkeeping only, no inverse recomputation or occurrence claim"},
    native_actions:0,provider_replays:0,object_acquisitions:0,ref_actions:0};
}
return runSelected24AuthorChecks;
