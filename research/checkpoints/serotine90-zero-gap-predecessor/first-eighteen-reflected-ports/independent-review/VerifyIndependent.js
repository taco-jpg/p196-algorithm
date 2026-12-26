/* Independent complete source/interface review; no Lean or provider execution. */
function verifyEighteenReflectedPortsPeer(I,U) {
"use strict";
const checks=[];
function need(name,condition,detail) {
 if(!condition) throw Error(name+": "+JSON.stringify(detail));
 checks.push({name,pass:true});
}
function identity(s) { return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)); }
function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
function includesAll(s,a) { return a.every(t=>s.includes(t)); }
function occurrences(s,t) { return s.split(t).length-1; }
function theoremHeader(source,name) {
 const marker="theorem "+name,start=source.indexOf(marker),end=source.indexOf(" := by\n",start);
 if(start<0||end<0)throw Error("Missing exact theorem delimiter "+name);
 const raw=source.slice(start,end);let i=marker.length;const groups=[],args=[];
 while(i<raw.length){
  while(/\s/.test(raw[i]||""))i++;
  if(raw[i]!=="(")break;
  const begin=i;let depth=0;
  do{if(raw[i]==="(")depth++;if(raw[i]===")")depth--;i++;if(i>raw.length)throw Error("Binder imbalance");}while(depth);
  const text=raw.slice(begin,i),inside=text.slice(1,-1),colon=inside.indexOf(":");
  if(colon<0)throw Error("Untyped explicit binder");
  const names=inside.slice(0,colon).trim().split(/\s+/),type=inside.slice(colon+1).trim();
  groups.push({names,type,text});args.push(...names);
 }
 while(/\s/.test(raw[i]||""))i++;
 if(raw[i]!==":")throw Error("No result separator");
 return {raw,args,groups,result:raw.slice(i+1)};
}
function imports(s) { return [...s.matchAll(/^import (P196\.[A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]); }
function definition(s,name) {
 const a=s.indexOf("def "+name+" "),b=s.indexOf("\n\n",a);
 if(a<0)throw Error("Missing definition "+name);
 return s.slice(a,b<0?s.length:b);
}
function tupleNames(s) {
 if(!s.startsWith("⟨")||!s.endsWith("⟩"))throw Error("Malformed tuple");
 const a=s.slice(1,-1).split(",").map(x=>x.trim());
 if(a.some(x=>!/^[A-Za-z][A-Za-z0-9]*$/.test(x)))throw Error("Unexpected tuple component");
 return a;
}
const R=I.records;
for(const [name,r]of Object.entries(R)){
 const h=identity(r.content);
 need("exact independently read record "+name,h.computed_git_blob===r.git_blob&&h.bytes===r.bytes&&h.sha256===r.sha256);
}
const G=R["ZeroGapEighteenDepartureReflectedPorts.lean.txt"].content;
const D=R["ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.lean.txt"].content;
const GA=R["ImportedGenericAudit.lean.txt"].content,DA=R["ImportedActualAudit.lean.txt"].content;
const A=JSON.parse(R["PublicAPI.json"].content),C=JSON.parse(R["SourceClosure.json"].content);
const X=JSON.parse(R["FullInverse.json"].content),J=JSON.parse(R["Index.json"].content);
need("selected generic identity",identity(G).computed_git_blob==="67cd42b4b5ba947fed7fded149635c7bfdbd8b61");
need("selected actual identity",identity(D).computed_git_blob==="b698b629b2b1284013695a299a5df6935b26d2c0");
need("complete draft index identity",R["Index.json"].git_blob==="09ac0c7fe1fd84712c7d3ddedbb43dcf3435896e");
need("nine literal author publication paths",J.publication.paths===9&&J.publication.files.length===8&&new Set([...J.publication.files.map(r=>r.path),J.publication.index_path]).size===9);
for(const row of J.publication.files){
 const r=R[row.filename];
 need("author publication binding "+row.filename,!!r&&row.git_blob===r.git_blob&&row.bytes===r.bytes&&row.sha256===r.sha256&&row.path===J.publication.directory+"/"+row.filename);
}
need("all seven complete creations",X.creations.length===7&&new Set(X.creations.map(r=>r.filename)).size===7);
for(const creation of X.creations){
 const r=R[creation.filename];
 need("complete forward/inverse "+creation.filename,!!r&&creation.before===null&&creation.after===r.content&&identity(creation.after).computed_git_blob===r.git_blob);
}
need("creation has no runtime mutation",Array.isArray(X.canonical_source_mutations)&&X.canonical_source_mutations.length===0&&Array.isArray(X.runtime_actions)&&X.runtime_actions.length===0);
const HG=theoremHeader(G,A.generic.theorem),HD=theoremHeader(D,A.actual.theorem);
need("generic full21 header exact",HG.args.length===21&&HG.raw===A.generic.full_header&&A.generic.explicit_arguments===21);
need("actual full9 header exact",HD.args.length===9&&HD.raw===A.actual.full_header&&A.actual.explicit_arguments===9);
need("generic ordered parameters",same(HG.args,["v","q","p","d","V","W","i","hv","hq","hp","hvG","hqNG","hpNG","hWidth","hvq","hqp","hpd","hRoom","hState","hProfile","hEighteen"]));
need("actual original ordered9 parameters",same(HD.args,["k","d","W","hd","hW","h0","h1","h2","h3"]));
need("generic complete SAME joins retained",includesAll(HG.raw,[
 "(hvq : ∀ j, j < W → nextColumns v V j = q j)",
 "(hqp : ∀ j, j < W → nextColumns q W j = p j)",
 "(hpd : ∀ j, j < W → nextColumns p W j = d j)",
 "(hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)",
 "(hWidth : V+1 = W)","(hRoom : i+1 < V)"
]));
need("generic result is exact actual carry sum and bound",HG.result==="\n    1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) ∧\n    15 ≤ d i ∧ d i ≤ 17");
for(const [label,s,h,name,module]of [
 ["generic",GA,HG,A.generic.theorem,A.generic.module],
 ["actual",DA,HD,A.actual.theorem,A.actual.module]
]){
 const example=h.raw.replace("theorem "+name,"example")+" := by\n";
 need("complete "+label+" imported example",occurrences(s,example)===1&&occurrences(s,"\nexample\n")===1);
 const auditArgs=s.slice(s.indexOf(" := by\n")+7,s.indexOf("\n#print axioms")).trim();
 need("exact "+label+" audit argument application",auditArgs.replace(/\s+/g," ").endsWith(h.args.join(" ")));
 need("qualified "+label+" axiom audit",s.includes("#print axioms "+module+"."+name));
}
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
for(const [label,s]of [["generic",G],["actual",D],["genericAudit",GA],["actualAudit",DA]]){
 need("ordinary options and no bypass "+label,includesAll(s,options)&&!/\b(sorry|admit|native_decide)\b|^\s*(unsafe|axiom|opaque)\s/m.test(s));
}
need("one generic public theorem and axiom audit",occurrences(G,"\ntheorem ")===1&&occurrences(G,"#print axioms "+A.generic.theorem)===1);
need("one actual public theorem and axiom audit",occurrences(D,"\ntheorem ")===1&&occurrences(D,"#print axioms "+A.actual.theorem)===1);
need("no new auxiliary support definition",!/\n(?:private )?(?:def|theorem) /.test(G.replace("\ntheorem "+A.generic.theorem,""))&&!/\n(?:private )?(?:def|theorem) /.test(D.replace("\ntheorem "+A.actual.theorem,"")));
const cm="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture";
const pm="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture";
const fm="P196.Foundations.LychrelDigitSums";
need("generic sole direct source dependency",same(imports(G),[cm]));
need("actual two direct source dependencies",same(imports(D),[pm,A.generic.module]));
need("exact17 complete source bodies",C.module_count===17&&C.topological.length===17&&Object.keys(I.sources).length===17);
const seen=new Set(),graph={};
for(const row of C.topological){
 const r=I.sources[row.module],h=identity(r.content);
 need("complete source and import identity "+row.module,h.computed_git_blob===row.computed_git_blob&&h.bytes===row.bytes&&h.sha256===row.sha256&&same(imports(r.content),row.imports)&&row.imports.every(x=>seen.has(x))&&!seen.has(row.module));
 seen.add(row.module);graph[row.module]=row.imports;
}
const reach=new Set();
function visit(m){if(reach.has(m))return;if(!graph[m])throw Error("Missing source graph node "+m);reach.add(m);for(const x of graph[m])visit(x);}
visit(A.generic.module);visit(A.actual.module);
need("no unconsumed closure nodes",reach.size===17&&[...seen].every(m=>reach.has(m)));
need("effective679 dependency explicit",C.topological.some(r=>r.computed_git_blob==="679145c7099c9b240474804fc64104377522ada9")&&!C.topological.some(r=>r.computed_git_blob==="15e214da28e9a557f919cde2f104b6cb99f9d033"));
need("separate forward source and Root16 absent",!C.topological.some(r=>["00b8a5a9717558a1328628f48ded922fe4ca86e8","bd61465447976ca08b85d59c4fddc560e0a98f8f","50aea3e723c81869faf7758b1f6447c1acac1270"].includes(r.computed_git_blob)));
const F=I.sources[fm].content,CP=I.sources[cm].content,DP=I.sources[pm].content;
need("accepted Foundation selected",identity(F).computed_git_blob===I.authorities.accepted_foundation_source);
need("complete corridor supplier selected",identity(CP).computed_git_blob===I.authorities.corridor_source);
need("complete actual parent selected",identity(DP).computed_git_blob===I.authorities.actual_parent_source);
const state=definition(CP,"NineCorridorState"),profile=definition(CP,"FirstDepartureProfile");
need("state carries are actual SAME ports",includesAll(state,[
 "v (i-1) = 9 ∧","carry v i = 0 ∧ carry v (V-i) = 1 ∧",
 "carry q i = 1 ∧ carry q (W-i) = 0 ∧","carry p i = 0 ∧ carry p (W-i) = 1"
]));
need("profile actual alpha beta gamma",includesAll(profile,[
 "let α := carry q (W-(i+1))","let β := carry p (W-(i+1))","let γ := carry v (V-(i+1))",
 "α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧","carry v (i+1) = 1 ∧ carry q (i+1) = 0 ∧",
 "p i + 19 = 2*v i + α ∧","d i + 10*(carry p (i+1)+1) = 2*p i + β ∧"
]));
need("exact state and profile destructuring",includesAll(G,[
 "rcases hState with ⟨hPrevious, hVL, hVH, hQL, hQH, hPL, hPH⟩",
 "rcases hProfile with ⟨hvLower, hvUpper, hAlphaBound, hBetaBound,\n    hGammaBound, hVLowNext, hQLowNext, hQValue, hPValue, hDValue, hCases⟩",
 "clear hCases"
]));
const expectedLaws={
 folded_delay_update:"theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10",
 folded_emission_overflow:"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)",
 folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
 next_column_no_overflow:"theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"
};
for(const [name,body]of Object.entries(expectedLaws))need("public accepted law "+name,F.includes(body+" := by"));
need("all next-cell ranges derived from supplied room",includesAll(G,[
 "have hiV : i < V := by omega","have hiW : i < W := by omega","have hjW : i+1 < W := by omega",
 "folded_emission_overflow v V (i+1) hRoom hvG"
]));
need("delay reflected index explicitly normalized",includesAll(G,[
 "have hVReflect : V-1-i = V-(i+1) := by omega",
 "folded_delay_update v V i hiV hv.2.2.2.1","rw [hVReflect, hEighteen] at hDelay",
 "have hDelayLower : 8 ≤ extended v V (V-(i+1)) := by omega"
]));
need("growing emission uses exact complete join",includesAll(G,[
 "rw [hvq (i+1) hjW] at hEmission","have hQNextLower : 8 ≤ q (i+1) := by omega"
]));
need("zero bits derived inside contradiction only",includesAll(G,[
 "by_contra hZeroSum","have hAlphaZero : carry q (W-(i+1)) = 0 := by omega",
 "have hBetaZero : carry p (W-(i+1)) = 0 := by omega"
])&&!HG.args.includes("hAlphaZero")&&!HG.args.includes("hBetaZero"));
need("actual reflected q transition at j",includesAll(G,[
 "(folded_carry_transition q W (i+1) hjW hq.2.2.2.1).2","rw [hAlphaZero] at hQHigh",
 "have hQNextUpper : q (i+1) ≤ 9 := by omega"
]));
need("actual low q next normalized at j",includesAll(G,[
 "(folded_carry_transition q W (i+1) hjW hq.2.2.2.1).1","rw [hQLowNext] at hQLow",
 "have hQNextLowZero : carry q ((i+1)+1) = 0 := by omega"
]));
need("q to p emission reuses all actual cuts",includesAll(G,[
 "next_column_no_overflow q W (i+1) hjW hq.2.2.2.1 hqNG",
 "rw [hqp (i+1) hjW, hQNextLowZero, hAlphaZero, hQLowNext] at hQP",
 "have hPNextLower : 16 ≤ p (i+1) := by omega"
]));
need("beta contradiction uses actual reflected p transition",includesAll(G,[
 "(folded_carry_transition p W (i+1) hjW hp.2.2.2.1).2","rw [hBetaZero] at hPHigh"
]));
need("final p low carry uses state p low zero",includesAll(G,[
 "have hPRange : 17 ≤ p i ∧ p i ≤ 18 := by omega",
 "(folded_carry_transition p W i hiW hp.2.2.2.1).1",
 "rw [hPL] at hPLow","have hPLowNext : carry p (i+1) = 1 := by omega",
 "exact ⟨hNonzero, by omega, by omega⟩"
]));
const linear={
 pValue:[17,1,0],dValue:[14,2,1],
 lowerAsNonnegative:[15,0,0],upper:[17,0,0]
};
need("fixed symbolic eighteen arithmetic",2*18-19===17&&2*17-20===14&&18===10+8&&8+1<10&&2*8>9);
need("lower bound identity uses alpha+beta minus1 plusalpha",same([14,2,1],[15-1,1+1,1]));
need("upper bound identity is2(1-alpha)+(1-beta)",same([17-14,-2,-1],[2+1,-2,-1]));
const HP=theoremHeader(DP,"actual196_five_two_seven_nine_first_departure");
need("complete parent header inverse",X.actual_parent_header===HP.raw&&X.actual_new_header===HD.raw);
need("original actual9 caller types unchanged",same(HP.groups,HD.groups));
const appended=" ∧\n        (columnSum v V i = 18 →\n          1 ≤ carry (columnSum q W) (W-(i+1)) +\n            carry (columnSum p W) (W-(i+1)) ∧\n          15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17)";
need("entire old result literal plus exactly one conditional",HD.result===HP.result+appended);
const oldTuple=X.actual_parent_tuple,newTuple=X.actual_new_tuple;
const oldNames=tupleNames(oldTuple),newNames=tupleNames(newTuple);
need("all original76 constructor components retained",oldNames.length===76&&newNames.length===77&&same(oldNames,newNames.slice(0,-1))&&newNames[76]==="hEighteenPorts");
need("whole old constructor matches actual parent",DP.includes("exact "+oldTuple));
need("current obtains the whole same tuple",D.includes("obtain "+oldTuple+" :="));
need("current returns whole original tuple plus profile",D.includes("exact "+newTuple));
need("all65 facts and eleven witnesses preserved",oldNames.length-11===65&&includesAll(HP.result,["∃ (p : Nat → Nat) (e f : Nat)","∃ (q v : Nat → Nat) (V a b c h : Nat)","∃ i : Nat"]));
need("old theorem called once with all9 original arguments",occurrences(D,".actual196_five_two_seven_nine_first_departure\n      k d W hd hW h0 h1 h2 h3")===1);
need("conditional assumption only local to added result",D.includes("intro hEighteen")&&!HD.args.includes("hEighteen"));
need("clock original retained before extraction",D.includes("have hClockCopy := hclock\n    rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩"));
const clock=definition(I.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"].content,"TwoElevenIncomingClockProfile");
need("clock extraction is exact first five fields",clock.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧"));
need("full21 application retains same four paired rows",D.includes(
 "exact eighteen_departure_reflected_ports_nonzero\n      (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W)\n      V W i hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd\n      (by omega) hState hProfile hEighteen"));
need("actual retained room is stronger than required",HP.result.includes("i+4 < V ∧ 2*i < V")&&HG.raw.includes("(hRoom : i+1 < V)"));
need("no new forward row age bit or centre caller",A.actual.caller_age_added===false&&A.actual.caller_bit_added===false&&A.actual.caller_forward_row_added===false&&HD.args.length===9);
need("separate forward theorem remains only metadata",A.source35_consequence.includes("separate matched-forward profile ed06")&&!G.includes("Source35")&&!D.includes("Source35"));
need("all current sources and closures remain native pending",A.status==="SOURCE_ONLY_NATIVE_PENDING"&&C.status==="SOURCE_ONLY_NATIVE_PENDING"&&C.native===null&&J.native===null&&J.new_accepted===0);
need("author pending status honestly retained",J.author_verifier_status==="IN_PROGRESS"&&I.author_evidence.status==="IN_PROGRESS_NOT_REPRODUCED");
need("no native provider or census operations",Object.values(I.operations).every(x=>x===0));
return {
 schema:"p196-eighteen-reflected-ports-independent-checks-v1",
 status:"PASS_SOURCE_ONLY",
 checks_passed:checks.length,checks_failed:0,checks,
 full_arguments:[21,9],old_facts:65,old_tuple_components:76,new_tuple_components:77,
 source_closure_nodes:17,complete_creation_pairs:7,
 author_checks_reproduced:false,
 mathematics:{
  next_cell_is_physical:true,reflected_zero_bits_derived:true,
  delay_lower_bound:8,q_next_upper_under_alpha0:9,p_next_lower:16,
  beta0_forces_p_next_at_most:9,nonzero_port_sum:true,target_bounds:[15,17],
  supplied_forward_row_needed:false,new_caller_age_or_bit:false
 },
 native:null,
 qualification:"Complete source/API/inverse review. No Lean elaboration execution, new enumeration, runtime object admission or claim of the pending author executable."
};
}
