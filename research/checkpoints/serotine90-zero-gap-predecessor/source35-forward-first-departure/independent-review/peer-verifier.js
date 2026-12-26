/* Independent source/API review; no Lean, provider, carrier or graph execution. */
function verifyPeerForwardRestriction(P,U) {
"use strict";
const checks=[];
function need(name,pass,detail){if(!pass)throw Error(name+": "+JSON.stringify(detail));checks.push({name,pass:true});}
function id(s){return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function has(s,parts){return parts.every(p=>s.includes(p));}
function header(s,name){
 const start=s.indexOf("theorem "+name),end=s.indexOf(" := by\n",start);
 if(start<0||end<0)throw Error("Missing header "+name);
 const h=s.slice(start,end);let at=("theorem "+name).length;const groups=[],args=[];
 while(at<h.length){
  while(/\s/.test(h[at]||""))at++;
  if(h[at]!=="(")break;
  const begin=at;let depth=0;
  do {if(h[at]==="(")depth++;if(h[at]===")")depth--;at++;if(at>h.length)throw Error("Binder imbalance");}while(depth);
  const raw=h.slice(begin,at),inside=raw.slice(1,-1),colon=inside.indexOf(":");
  if(colon<0)throw Error("Untyped binder");
  const names=inside.slice(0,colon).trim().split(/\s+/);
  groups.push({raw,names,type:inside.slice(colon+1).trim()});args.push(...names);
 }
 while(/\s/.test(h[at]||""))at++;
 if(h[at]!==":")throw Error("No result separator");
 return {raw:h,groups,args,result:h.slice(at+1)};
}
function declaration(s,needle){
 const a=s.indexOf(needle);if(a<0)throw Error("Declaration absent "+needle);
 const b=s.indexOf("\n\n",a);return s.slice(a,b<0?s.length:b);
}
for(const [name,pin]of Object.entries(P.raw_records)){
 need("exact separately retrieved record:"+name,id(pin.content).computed_git_blob===pin.git_blob&&id(pin.content).bytes===pin.bytes&&id(pin.content).sha256===pin.sha256);
}
const I=JSON.parse(P.raw_records.author_input.content),A=JSON.parse(I.files["PublicAPI.json"]),
 C=JSON.parse(I.files["SourceClosure.json"]),G=P.raw_records.generic.content,D=P.raw_records.actual.content;
need("separately fetched generic matches author full body",G===I.files["ZeroGapSource35FirstDepartureRestriction.lean.txt"]);
need("separately fetched actual matches author full body",D===I.files["ZeroGapActualSource35FirstDepartureRestriction.lean.txt"]);
need("exact generic selected",id(G).computed_git_blob==="00b8a5a9717558a1328628f48ded922fe4ca86e8");
need("exact actual selected",id(D).computed_git_blob==="bd61465447976ca08b85d59c4fddc560e0a98f8f");
need("complete seven-file inverse identity",id(JSON.stringify(I.inverse,null,2)+"\n").computed_git_blob==="0fbfef7c104e6cde41eb3220c86ed55c1371a1b7");
const g=header(G,A.generic.theorem),a=header(D,A.actual.theorem),
 old=header(I.parent.actual_source,"actual196_five_two_seven_nine_first_departure");
need("generic full30 argument order",same(g.args,["v","q","p","d","r","V","W","i","hv","hq","hp","hd","hr","hvG","hqNG","hpNG","hdNG","hWidth","hvq","hqp","hpd","hdr","hRoom","hState","hProfile","hi5","hdLow3","hdHigh3","hrHigh3","hNines"]));
need("actual full13 argument order",same(a.args,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"]));
need("old9 typed inputs byte-exact",same(a.groups.slice(0,old.groups.length),old.groups));
need("all four forward inputs explicit",same(a.args.slice(9),["r","hr","hr2","hrHigh3"]));
need("forward supplied SAME canonical r and width",a.groups.find(x=>x.names[0]==="hr").type==="Canonical (orbit 196 (k+1)) r W");
need("forward paired column2=15 explicit",a.groups.find(x=>x.names[0]==="hr2").type==="columnSum r W 2 = 15");
need("forward reflected high3=1 explicit",a.groups.find(x=>x.names[0]==="hrHigh3").type==="carry (columnSum r W) (W-3) = 1");
need("no new caller age",a.args.every(n=>n!=="hk")&&A.actual.no_new_caller_age===true);
const suffix=" ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i";
need("whole old65-fact result exact plus one profile",a.result===old.result+suffix);
need("full API headers match actual complete source",g.raw===A.generic.full_header&&a.raw===A.actual.full_header);
const originalTuple=I.inverse.actual_parent_tuple,newTuple=I.inverse.actual_new_tuple;
need("old76 constructor components",originalTuple.slice(1,-1).split(",").length===76);
need("new77 constructor components",newTuple.slice(1,-1).split(",").length===77);
need("exact original constructor and appended proof",newTuple===originalTuple.slice(0,-1)+", hForwardProfile⟩");
need("SAME old constructor obtained and returned",D.includes("obtain "+originalTuple+" :=")&&D.includes("exact "+newTuple)&&I.parent.actual_source.includes("exact "+originalTuple));
for(const [which,h,filename]of[["generic",g,"ImportedGenericAudit.lean.txt"],["actual",a,"ImportedActualAudit.lean.txt"]]){
 const s=I.files[filename],e="example"+h.raw.slice(("theorem "+A[which].theorem).length);
 need(which+":full imported result and all inputs",s.includes(e+" := by\n"));
 const call=s.slice(s.indexOf(" := by\n")+8,s.indexOf("\n\n#print axioms")).trim().split(/\s+/);
 need(which+":full unspecialized exact application",call[0]==="exact"&&call[1].split(".").pop()===A[which].theorem&&same(call.slice(2),h.args));
 need(which+":one complete imported example",(s.match(/^example\b/gm)||[]).length===1);
}
need("complete exact support predicate",G.includes(A.generic.profile_definition));
need("delta is actual reflected d carry",A.generic.profile_definition.includes("let δ := carry d (W-(i+1))"));
need("18 branch retains free actual delta",A.generic.profile_definition.includes("r i = 8+4*α+2*β+δ")&&!/δ = 1/.test(A.generic.profile_definition));
need("actual remaining cases exactly14/18",A.generic.profile_definition.includes("(v i = 14 ∨ v i = 18)"));
need("14 branch retains all six exact equalities",A.generic.profile_definition.includes("q i = 4 ∧ p i = 9 ∧ α = 0 ∧ β = 1 ∧\n    d i = 9 ∧ r i = 9"));
need("18 branch retains bounds9..15",A.generic.profile_definition.includes("9 ≤ r i ∧ r i ≤ 15"));
need("18 full source bodies",Object.keys(I.sources).length===18&&C.module_count===18&&C.topological.length===18);
const seen=new Set();
for(const node of C.topological){
 const raw=I.sources[node.module],identity=id(raw);
 need("dependency exact raw identity:"+node.module,identity.bytes===node.bytes&&identity.computed_git_blob===node.computed_git_blob&&identity.sha256===node.sha256);
 const imports=[...raw.matchAll(/^import (P196[^\s]+)$/gm)].map(m=>m[1]);
 need("dependency complete P196 imports:"+node.module,same(imports,node.imports)&&imports.every(m=>seen.has(m)));
 seen.add(node.module);
}
need("generic direct supplier exact Root16",C.topological.find(n=>n.module.endsWith(".ZeroGapSixteenDepartureNextTargetLow")).computed_git_blob==="50aea3e723c81869faf7758b1f6447c1acac1270");
need("actual parent exact corrected first-departure source",id(I.parent.actual_source).computed_git_blob==="643057d6a4f06490c09a3438864e093ece3d9320");
need("effective generic679 selected",C.topological.find(n=>n.module.endsWith(".ZeroGapTwoElevenThreeFourIncomingProfile")).computed_git_blob==="679145c7099c9b240474804fc64104377522ada9");
need("failed15e absent from effective closure",!C.topological.some(n=>n.computed_git_blob==="15e214da28e9a557f919cde2f104b6cb99f9d033"));
const foundation=I.sources["P196.Foundations.LychrelDigitSums"],
 corridor=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"],
 sixteen=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"];
need("Foundation accepted exact8a source",id(foundation).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
need("actual Canonical finite value equality layout",declaration(foundation,"def Canonical").includes("0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
need("actual value-injectivity complete finite digit interface",has(declaration(foundation,"theorem value_injective"),["(a b : Nat → Nat) (L : Nat)","(ha : ∀ i, i < L → a i ≤ 9)","(hb : ∀ i, i < L → b i ≤ 9)","value a L = value b L",": ∀ i, i < L → a i = b i"]));
need("actual canonical-next export width unchanged",has(declaration(foundation,"theorem canonical_next_no_overflow"),["(hc : carry (columnSum d L) L = 0)","Canonical (Lychrel196.step n) (output (columnSum d L)) L"]));
need("whole supplied r join from same numeric value",has(D,["canonical_next_no_overflow (orbit 196 k) d W hd hdNG","value_injective (output (columnSum d W)) r W","(fun j _ => output_bounded _ j) hr.2.1","(hNextCan.2.2.2.trans hr.2.2.2.symm)"]));
need("actual forward orbit successor is definitional",declaration(foundation,"def orbit").includes("| k + 1 => step (orbit n k)")&&D.includes("have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl"));
need("full forward column equality includes reflected digit",has(D,["have hdr : ∀ j, j < W →","have hMirror : W-1-j < W := by omega","rw [hOutputEq j hj, hOutputEq (W-1-j) hMirror]"]));
need("actual target nongrowth from accepted outer5 law",D.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)"));
need("actual low2 and low3 computed from supplied prefix",has(D,["have hdLow2 : carry (columnSum d W) 2 = 0","simp [carry, h0, h1]","have hdLow3 : carry (columnSum d W) 3 = 0","simp [carry, h0, h1, h2]"]));
need("actual reflected3 follows actual r2 equation",has(D,["have hHigh3Bound := carry_bounded (columnSum d W) W hdAdm.2.2.1","rw [hdr 2 (by omega), hr2, hdLow3, h2, hdLow2, hReflect2] at hForward2","have hdHigh3 : carry (columnSum d W) (W-3) = 1 := by omega"]));
need("d9 corridor covers3/4 explicitly and5 onward",has(D,["by_cases hThree : j = 3","using h3","by_cases hFour : j = 4","using hdNine","(hEarlier j (by omega) hji).2.2.2.1"]));
need("fourth corridor projection is actual d9",declaration(corridor,"def NineCorridorColumn").includes("v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧"));
need("induction invariant transports all three actual ports",has(G,["have hRun : ∀ n, 3+n ≤ i →","carry d (3+n) = 0 ∧ carry d (W-(3+n)) = 1 ∧","carry r (W-(3+n)) = 1 := by","induction n with"]));
need("induction base has three supplied facts",G.includes("And.intro hdLow3 (And.intro hdHigh3 hrHigh3)"));
need("induction step stays strictly before the departure",G.includes("hNines (3+n) (by omega) (by omega)")&&G.includes("have hj : 3+n < W := by omega"));
need("induction reflected index explicitly normalized",G.includes("have hReflect : W-1-(3+n) = W-((3+n)+1) := by omega"));
need("both step reflected carry bits explicitly bounded",has(G,["carry_bounded d W hd.2.2.1\n        (W-((3+n)+1))","carry_bounded r W hr.2.2.1\n        (W-((3+n)+1))"]));
need("induction output9 uses actual full d-r edge",has(G,["next_column_no_overflow d W (3+n) hj hd.2.2.2.1 hdNG","rw [hdr (3+n) hj, hLowNext, hHigh, hNine, hLow, hReflect,","have hRNine : r (3+n) = 9 := by omega"]));
need("Nat successor association explicitly aligned",G.includes("have hIndex : 3+Nat.succ n = (3+n)+1 := by omega")&&G.includes("simpa only [hIndex] using And.intro hLowNext"));
need("finite induction concludes at exact i",G.includes("have hIndex : 3+(i-3) = i := by omega")&&G.includes("have h := hRun (i-3) (by omega)"));
need("profile copied before destructive decomposition",G.indexOf("have hStateOriginal := hState")<G.indexOf("rcases hState")&&G.indexOf("have hProfileOriginal := hProfile")<G.indexOf("rcases hProfile"));
need("physical carry lower bounds for d and r",has(G,["have hDeltaBound := carry_bounded d W hd.2.2.1","have hRNextBound := carry_bounded r W hr.2.2.1","have hDLower : 9 ≤ d i := by omega","have hRLower : 9 ≤ r i := by omega"]));
need("15 exclusion uses p-low recurrence and d lower bound",has(G,["have hNotFifteen : v i ≠ 15","have hPRange : 11 ≤ p i ∧ p i ≤ 12","have hPLowNext : carry p (i+1) = 1"]));
need("16 uses exact existing Root16 on preserved same state/profile",has(G,["sixteen_departure_target_nine_next_low v q p d V W i","hStateOriginal hProfileOriginal hSixteen hNine","have hNextLow : d (i+1) ≤ 8 := hFollowing.2.2"]));
need("16 following reflected bit is normalized and bounded",has(G,["(W-((i+1)+1)) (Nat.sub_le W ((i+1)+1))","have hNextReflect : W-1-(i+1) = W-((i+1)+1)","folded_carry_transition d W (i+1) hjW hd.2.2.2.1","rw [hHighNext, hNextReflect] at hNextHigh"]));
need("Root16 exact width guard matches new generic input",g.raw.includes("(hRoom : i+1 < V)")&&sixteen.includes("(hRoom : i+1 < V)"));
need("actual stronger old room remains literal",a.result.includes("i+4 < V ∧ 2*i < V")&&D.includes("hvq hqp hpd hdr (by omega) hState hProfile hi5"));
need("17 uses actual d low carry and d-r emission",has(G,["have hNotSeventeen : v i ≠ 17","have hDRange : 10 ≤ d i ∧ d i ≤ 13","have hDLowNext : carry d (i+1) = 1","rw [hdr i hiW, hDHighI, hDLowI, hReflect] at hDR"]));
need("14 forces actual alpha0/beta1 and both next values9",has(G,["have hAlphaZero : carry q (W-(i+1)) = 0","have hBetaOne : carry p (W-(i+1)) = 1","have hDeltaOne : carry d (W-(i+1)) = 1","have hRNine : r i = 9"]));
need("18 leaves actual delta in exact affine emission",A.proof_scope.eighteen.r==="8+4alpha+2beta+actual_delta"&&A.proof_scope.actual_reflected_delta_fixed===false);
const affine=[["15 d maximum",2+2+1,5],["16 d maximum",6+2+1,9],["17 d maximum",10+2+1,13],["17 r maximum",2*13+1-20,7],["14 selected d",2*9+1-10,9],["14 selected r",2*9+1-10,9],["18 r maximum",8+4+2+1,15]];
for(const [label,value,wanted]of affine)need("fixed affine identity:"+label,value===wanted);
for(const f of I.inverse.creations){
 need("whole creation exact:"+f.filename,f.before===null&&f.after===I.files[f.filename]);
 need("whole inverse returns absence:"+f.filename,f.after===I.files[f.filename]&&f.before===null);
}
need("exact7 creations / no canonical or runtime action",I.inverse.creations.length===7&&I.inverse.canonical_source_paths_written.length===0&&I.inverse.runtime_actions.length===0);
for(const s of [G,D,I.files["ImportedGenericAudit.lean.txt"],I.files["ImportedActualAudit.lean.txt"]]){
 need("ordinary source flags:"+id(s).computed_git_blob,has(s,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])&&!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
}
need("global source35 selector explicitly absent",A.source35_link.source35_selector_proved_here===false&&A.source35_link.source35_module_imported===false&&A.actual.arbitrary_5279_restriction===false);
need("external source35 timing remains conditional",A.source35_link.supplied_next_row==="a@(t−17), same width as d@(t−18)"&&A.actual.exact_forward_time==="k+1");
need("all sources remain native pending",A.status==="SOURCE_ONLY_NATIVE_PENDING"&&C.native===null);
const reproduction=Function(P.raw_records.author_verifier.content+"\nreturn verifyForwardRestriction;")()(I);
need("author152 exact independent reproduction",reproduction.checks_passed===152&&JSON.stringify(reproduction,null,2)+"\n"===P.raw_records.author_checks.content);
return {schema:"p196-source35-forward-restriction-independent-checks-v1",status:"PASS_SOURCE_ONLY",
 checks_passed:checks.length,checks_failed:0,checks,
 selected:{generic:id(G),actual:id(D)},full_arities:[30,13],
 original_facts:65,original_tuple_components:76,current_tuple_components:77,
 complete_source_closure_nodes:18,author152_exact_reproduction:true,
 observations:{concrete_source_defect_found:false,free_delta_preserved:true,
  supplied_forward_row_required:true,global_selector_proved:false,branch_occurrence_proved:false,
  lean_executed:false,new_scalar_census:false,provider_acquisition:false,ref_mutation:false},
 qualification:"Source/API and mathematical review only. No Lean elaboration result or original product/custody acceptance. The supplied forward source35 linkage is conditional metadata, not an imported global selector."
};
}
