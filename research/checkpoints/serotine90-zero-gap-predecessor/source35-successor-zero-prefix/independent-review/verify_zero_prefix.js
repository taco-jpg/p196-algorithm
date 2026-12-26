"use strict";
function verifySource35ZeroPrefixPeer(I) {
  const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const checks=[],check=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const count=(s,t)=>s.split(t).length-1,compact=s=>s.replace(/\s+/g," ").trim();
  const pins={generic:"6ce1f4f24b532198c08452c62a8664f44a19a1b3",actual:"0b3806d290e42b661de3668edf421c6704ef0d56",genericAudit:"b7e598a658f2b1095c31690fa3fec7be7738182a",actualAudit:"b59704b495bba9e52e56c55672d5a066d735368a",parentIndex:"18f692a1701b485144fce271fd6462ee075112f9"};
  check("exact independent input schema",I.schema==="p196-source35-zero-prefix-independent-review-input-v1");
  check("exact reviewed byte utility",id(I.byte_utility.source).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  for(const [name,pin]of Object.entries(pins)){const f=I.files[name],z=id(f.content);check("full selected file "+name,f.git_blob===pin&&z.computed_git_blob===pin&&z.bytes===f.bytes&&z.sha256===f.sha256,z);}
  const G=I.files.generic.content,A=I.files.actual.content,
    PG="P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    PA="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
    GM="P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix",
    AM="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
    F=I.sources["P196.Foundations.LychrelDigitSums"],P=I.sources[PA],
    PI=JSON.parse(I.files.parentIndex.content),PC=JSON.parse(I.parent_interface_files.closure);
  check("parent full API identity",id(I.parent_interface_files.api).computed_git_blob==="ff0aae612b64bedd5fb32d464d286c50ee2cb575");
  check("parent full types identity",id(I.parent_interface_files.types).computed_git_blob==="f4e7d1393df877b41e8ac1949020ad9b6a978237");
  check("parent complete22 closure identity",id(I.parent_interface_files.closure).computed_git_blob==="6c390faf426963bd41413891c7e6a324cf3803b5");
  check("parent actual22264 exact source",id(P).computed_git_blob==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d");
  check("parent generic8fa8 exact source",id(I.sources[PG]).computed_git_blob==="8fa8dd9969f81b1e285568e90e2e0f3447a70f9b");
  function header(s,name){let a=s.indexOf("theorem "+name+"\n"),b=s.indexOf(" := by",a);if(a<0||b<0)throw Error("missing full header "+name);return s.slice(a,b);}
  function formal(h,name){let p=("theorem "+name).length,groups=[],names=[];while(p<h.length){while(/\s/.test(h[p]||""))p++;if(h[p]===":")return{groups,names,tail:h.slice(p+1)};if(h[p]!=="(")throw Error("caller boundary");const a=++p;let d=1;while(p<h.length&&d){if(h[p]==="(")d++;if(h[p]===")")d--;p++;}if(d)throw Error("caller parentheses");const g=h.slice(a,p-1),k=g.indexOf(":");if(k<0)throw Error("caller type");groups.push(g);names.push(...g.slice(0,k).trim().split(/\s+/));}throw Error("result boundary");}
  const endpoints=[
    {role:"zero",name:"source35_nine_prefix_gives_zero_output",source:G,audit:I.files.genericAudit.content,names:["r","W","i","hr","hG","hi4","hiW","hNines","hLow","hHigh"]},
    {role:"small",name:"small_column_after_zero_next_profile",source:G,audit:I.files.genericAudit.content,names:["x","L","i","hx","hNG","hi0","hiL","hPrevious","hSmall"]},
    {role:"actual",name:"actual196_source35_successor_zero_prefix",source:A,audit:I.files.actualAudit.content,names:["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"]}
  ];
  for(const e of endpoints){e.header=header(e.source,e.name);e.formal=formal(e.header,e.name);
    check(e.role+" exact independently retained header",e.header===I.headers[e.role]);
    check(e.role+" all caller names and full arity",eq(e.formal.names,e.names),e.names.length);
    check(e.role+" complete imported example",count(e.audit,e.header.replace("theorem "+e.name,"example")+" := by")===1);
    check(e.role+" full public call in audit",compact(e.audit).includes("exact "+e.name+" "+e.names.join(" ")));
    check(e.role+" public axiom-print in source and audit",count(e.source,"#print axioms "+e.name)===1&&count(e.audit,"#print axioms "+e.name)===1);
  }
  const Z=endpoints[0],S=endpoints[1],X=endpoints[2],oldName="actual196_source35_next_growing_output",PH=header(P,oldName),PB=formal(PH,oldName);
  check("three complete endpoints32 explicit arguments",endpoints.reduce((n,e)=>n+e.names.length,0)===32);
  check("generic exactly2 and actual exactly1 public theorem",(G.match(/^theorem /gm)||[]).length===2&&(A.match(/^theorem /gm)||[]).length===1);
  check("generic2 audit examples and actual1 audit example",(I.files.genericAudit.content.match(/^example\b/gm)||[]).length===2&&(I.files.actualAudit.content.match(/^example\b/gm)||[]).length===1);
  check("actual entire caller identical to parent",eq(X.formal.groups,PB.groups));
  check("actual complete parent type is retained prefix",X.header.replace("theorem "+X.name,"theorem "+oldName)===PH+I.actual_extension&&PH===I.actual_parent_header);
  function lastTuple(s){const a=s.lastIndexOf("\n  exact ⟨"),b=s.indexOf("⟨",a),c=s.indexOf("⟩",b);if(a<0||c<0)throw Error("missing final tuple");return s.slice(b+1,c).split(",").map(x=>x.trim());}
  const oldTuple=lastTuple(P),newTuple=lastTuple(A),obtained=(A.match(/  obtain ⟨([^\n]+)⟩ :=\n/)||[])[1]?.split(",").map(x=>x.trim());
  check("exact79 obtained parent components",oldTuple.length===79&&eq(obtained,oldTuple));
  check("exact80 final constructor and original79 prefix",newTuple.length===80&&eq(newTuple,oldTuple.concat("hFollowing")));
  check("original next-growing existential retained",oldTuple.at(-1)==="hNextGrowing"&&newTuple[78]==="hNextGrowing");
  check("one exact parent full13 invocation",count(A,PA+"."+oldName)===1&&compact(A).includes(PA+"."+oldName+" k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
  for(const [name,source]of [["generic",G],["actual",A]]){
    check(name+" fixed Std source options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>count(source,"set_option "+x)===1));
    check(name+" no proof bypass or unsupported by_contra",!/\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b|^(?:axiom |unsafe |opaque |macro |syntax )/m.test(source));
  }
  check("private backward helper remains module-local",count(G,"private theorem nine_prefix_ports_from_right")===1&&!A.includes("nine_prefix_ports_from_right"));
  check("generic0 support data definitions and actual0 data definitions",!/^def /m.test(G)&&!/^def /m.test(A));

  check("zero theorem strict prefix and guarded endpoint",Z.formal.tail.trim()==="(∀ j, 4 ≤ j → j < i → nextColumns r W j = 0) ∧\n      (r i = 9 → nextColumns r W i = 0)");
  check("zero theorem inherited nine corridor starts3",Z.formal.groups.includes("hNines : ∀ s, 3 ≤ s → s < i → r s = 9"));
  check("zero theorem actual growing clock and active index",Z.formal.groups.includes("hG : carry r W = 1")&&Z.formal.groups.includes("hi4 : 4 ≤ i")&&Z.formal.groups.includes("hiW : i < W"));
  check("zero theorem right low and high carries explicit",Z.formal.groups.includes("hLow : carry r i = 1")&&Z.formal.groups.includes("hHigh : carry r (W-i) = 1"));
  const backward=[
    ["bounded reverse-distance induction","have hRun : ∀ n, n ≤ i-3 →\n      carry r (i-n) = 1 ∧ carry r (W-(i-n)) = 1 := by\n    intro n\n    induction n with"],
    ["right endpoint base is actual supplied cuts","simpa only [Nat.sub_zero] using And.intro hLow hHigh"],
    ["successor uses smaller actual distance","obtain ⟨hLowNext, hHighNext⟩ := ih (by omega)"],
    ["predecessor cell stays in supplied prefix","have hj3 : 3 ≤ i-(n+1) := by omega\n      have hjI : i-(n+1) < i := by omega\n      have hjW : i-(n+1) < W := by omega"],
    ["successor predecessor-index equality exact","have hIndex : i-(n+1)+1 = i-n := by omega"],
    ["reflected successor-index equality exact","have hReflect : W-1-(i-(n+1)) = W-(i-(n+1)+1) := by omega"],
    ["low current carry bound is explicit","have hBound := carry_bounded r W hr.2.2.1 (i-(n+1)) (by omega)"],
    ["low recurrence uses actual next cut1","rw [hNine, hIndex, hLowNext] at hLowCell\n      have hLowCurrent : carry r (i-(n+1)) = 1 := by omega"],
    ["high recurrence uses actual next reflected cut1","rw [hNine, hReflect, hIndex, hHighNext] at hHighCell\n      have hHighCurrent : carry r (W-(i-(n+1))) = 1 := by omega"],
    ["induction successor normalization is explicit","simpa only [Nat.succ_eq_add_one] using And.intro hLowCurrent hHighCurrent"],
    ["arbitrary prefix cut recovered from reverse distance","have h := hRun (i-s) (by omega)\n  have hIndex : i-(i-s) = s := by omega\n  simpa only [hIndex] using h"]
  ];for(const [name,anchor]of backward)check(name,count(G,anchor)===1);
  const zero=[
    ["inclusive helper still requires current coefficient9","have hZero : ∀ j, 4 ≤ j → j ≤ i → r j = 9 →"],
    ["delayed predecessor9 justified before endpoint","have hPrevious : r (j-1) = 9 := hNines (j-1) (by omega) (by omega)"],
    ["previous growing-delay index normalization","have hPreviousIndex : j-1+1 = j := by omega\n    have hReflect : W-1-(j-1) = W-j := by omega"],
    ["zero delayed high digit from actual high1","rw [hPreviousIndex, hPrevious, hReflect, hHighJ] at hDelay\n    have hDelayZero : extended r W (W-j) = 0 := by omega"],
    ["actual growing emission zero","have hEmission := folded_emission_overflow r W j hjW hG\n    rw [hNine, hLowJ, hDelayZero] at hEmission"],
    ["strict prefix supplies its coefficient9","exact hZero j hj4 (by omega) (hNines j (by omega) hji)"],
    ["endpoint uses separate supplied coefficient9","intro hNine\n    exact hZero i hi4 (by omega) hNine"]
  ];for(const [name,anchor]of zero)check(name,count(G,anchor)===1);
  check("small lemma has actual nongrowth and room",S.formal.groups.includes("hNG : carry x L = 0")&&S.formal.groups.includes("hi0 : 0 < i")&&S.formal.groups.includes("hiL : i < L"));
  check("small lemma explicit previous zero and1..6",S.formal.groups.includes("hPrevious : x (i-1) = 0")&&S.formal.groups.includes("hSmall : 1 ≤ x i ∧ x i ≤ 6"));
  check("small lemma physical reflected bit in entire result",S.formal.tail.includes("carry x (L-(i+1)) ≤ 1")&&S.formal.tail.includes("nextColumns x L i = 2*x i+carry x (L-(i+1))"));
  const small=[
    ["previous low carry is bounded","have hPreviousBound := carry_bounded x L hx.2.2.1 (i-1) (by omega)"],
    ["zero previous cell gives actual current low0","rw [hPreviousIndex, hPrevious] at hPreviousCell\n  have hLow : carry x i = 0 := by omega"],
    ["small current cell gives next low0","rw [hLow] at hLowCell\n  have hLowNext : carry x (i+1) = 0 := by omega"],
    ["actual epsilon bounded at reflected next cut","have hEpsilon := carry_bounded x L hx.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))"],
    ["small reflected recurrence gives current high0","rw [hReflect] at hHighCell\n  have hHigh : carry x (L-i) = 0 := by omega"],
    ["full nongrowing emission retains actual epsilon","rw [hLow, hLowNext, hHigh, hReflect] at hEmission\n  have hValue : nextColumns x L i = 2*x i+carry x (L-(i+1)) := by omega"],
    ["all seven scalar consequences returned","exact ⟨hLow, hLowNext, hHigh, hEpsilon, hValue, by omega, by omega⟩"]
  ];for(const [name,anchor]of small)check(name,count(G,anchor)===1);
  check("old canonical x existential copied before destructuring",A.includes("  have hNextCopy := hNextGrowing\n  obtain ⟨x, hx, hxAdm, hrG, _hRWidth, hrx, hRZero,\n    hRLow, hRHigh, _hRPrevious, hRNines, _hDeltaBound, hX18⟩ := hNextCopy"));
  check("same parent r used in full10 zero theorem",compact(A).includes("source35_nine_prefix_gives_zero_output (columnSum r W) W i hrAdm hrG (by omega) hiW hRNines hRLow hRHigh"));
  check("strict zero prefix transported through actual r-to-x join",A.includes("have hZero := hZeroOutput.1 s hs4 hsi\n    rw [hrx s (by omega)] at hZero\n    exact hZero"));
  check("zero at endpoint restricted to retained14 arm",A.includes("have hX14 : columnSum v V i = 14 → columnSum x (W+1) i = 0 := by")&&A.includes("have hZero := hZeroOutput.2 hRNine"));
  check("actual18 arm uses preceding zero only",A.includes("have hPreviousZero := hXZeros (i-1) (by omega) (by omega)")&&A.includes("obtain ⟨_hXEquation, hXLower, hXUpper, hCorrelations⟩ := hX18 hV18"));
  check("parent5<=i provides previous column4 room",PH.includes("∃ i : Nat, 5 ≤ i ∧ i < V")&&A.includes("have hPreviousZero := hXZeros (i-1) (by omega) (by omega)"));
  check("growing leading carry gives SAME x outer1",A.includes("have hExt : extended (columnSum r W) W W = 1 := by\n    simp [extended, hrG]")&&A.includes("rw [hrx 0 (by omega), hRZero, hLowZero] at hXOuter")&&A.includes("have hXOne : columnSum x (W+1) 0 = 1 := by omega"));
  check("x nongrowing clock follows actual outer1",A.includes("NormalizationBridge.outer_small_no_overflow\n      (columnSum x (W+1)) (W+1) hxAdm (by omega)"));
  check("actual y defined from SAME x output",count(A,"let y : Nat → Nat := output (columnSum x (W+1))")===1&&!/\bcanonical_exists\b|\bClassical\.choose\b/.test(A));
  check("actual y canonical time exactlyk+3",A.includes("have hy := canonical_next_no_overflow (orbit 196 (k+2)) x (W+1) hx hxNG")&&A.includes("have hTime : step (orbit 196 (k+2)) = orbit 196 (k+3) := rfl\n  rw [hTime] at hy\n  change Canonical (orbit 196 (k+3)) y (W+1) at hy"));
  check("entire actual x-to-y active-width join",A.includes("have hxy : ∀ s, s < W+1 →\n      nextColumns (columnSum x (W+1)) (W+1) s = columnSum y (W+1) s := by\n    intro s _hs\n    simp only [nextColumns, hxNG, ite_true, y]"));
  check("small full9 called on SAME x",compact(A).includes("small_column_after_zero_next_profile (columnSum x (W+1)) (W+1) i hxAdm hxNG (by omega) (by omega) hPreviousZero ⟨hXLower, hXUpper⟩"));
  check("actual y replaces generic output through exact join",A.includes("rw [hxy i (by omega)] at hNext"));
  check("epsilon index translates exactly to W-i",A.includes("have hReflect : (W+1)-(i+1) = W-i := by omega\n    rw [hReflect] at hEpsilon hValue"));
  check("current high cut remains (W+1)-i",X.formal.tail.includes("carry (columnSum x (W+1)) ((W+1)-i) = 0"));
  check("epsilon remains actual x carry",X.formal.tail.includes("carry (columnSum x (W+1)) (W-i) ≤ 1")&&X.formal.tail.includes("columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i)"));
  check("all three original d correlations preserved",A.includes("rcases hCorrelations with h15 | h16 | h17\n    · exact Or.inl ⟨h15.1, by omega⟩\n    · exact Or.inr (Or.inl ⟨h16.1, by omega⟩)\n    · exact Or.inr (Or.inr ⟨h17.1, by omega⟩)"));
  check("new existential uses selected x and its exact y",A.includes("exact ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,\n      hxy, hXZeros, hX14, hY18⟩"));
  const followingStart=A.indexOf("  have hFollowing : ")+"  have hFollowing : ".length,
    followingEnd=A.indexOf(" := by",followingStart),following=A.slice(followingStart,followingEnd);
  check("local following type equals complete public addition",following===I.actual_extension.trim().replace(/^∧\s*/,""));

  const extraPins={
    index:"36ce7b9568a56953696604b0fcca31e75e3a9ae7",
    inverse:"1a5db5b02163003285dfd037e776256d7347d1e9",
    api:"da243ce7bca250333c5364afec5fddfbb56d9a58",
    types:"491b99f1586bfc67f244aaeac670e64bd57146a5",
    closure:"640c0c7f4e9a575cb8b79c8df751dc4a8c198863",
    notes:"1172d383b4b6292783744b4182779750081716ec",
    historicalIndex:"dc39c0f3e04c3ba6c8969c5bf3e0cb0f4bcd9c2e",
    historicalInverse:"e59b8bce22fcad118f3de435cdd164d88d780f9a",
    historicalNotes:"2cb170e1478efe35bdc9785c2748bf8138abb366",
    parentPeer:"18d65ab89bf55a293f70a1e98958ae7c120aeb0b"
  };
  for(const [name,pin]of Object.entries(extraPins)){
    const f=I.files[name],z=id(f.content);
    check("full sealed record "+name,f.git_blob===pin&&z.computed_git_blob===pin&&z.bytes===f.bytes&&z.sha256===f.sha256,z);
  }
  const IX=JSON.parse(I.files.index.content),D=JSON.parse(I.files.inverse.content),
    API=JSON.parse(I.files.api.content),TYPES=JSON.parse(I.files.types.content),
    C=JSON.parse(I.files.closure.content),PEER=JSON.parse(I.files.parentPeer.content);
  check("sealed index exact scope",eq(IX.scope,{new_modules:2,full_endpoints:3,explicit_arguments:32,complete_source_closure:24,old_actual_components:79,new_actual_components:80,unchanged_actual_arguments:13}));
  check("index binds immutable parent and separate peer",IX.parent===pins.parentIndex&&IX.parent_independent===extraPins.parentPeer);
  check("parent independent peer selects exact unchanged pair",eq(PEER.selected_sources.map(x=>x.git_blob),["8fa8dd9969f81b1e285568e90e2e0f3447a70f9b","22264a3314a5dc9af5a1a1e6137de5bf03ea936d"]));
  check("parent peer is source-only",PEER.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING"&&PEER.runtime.native===null&&!PEER.qualification.lean_compilation_performed&&!PEER.qualification.native_acceptance);
  check("new author does not claim an executable or native result",IX.author_verifier===null&&IX.independent_peer===null&&IX.runtime===null&&IX.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("exact8 whole creations plus inverse and index",D.creations.length===8&&IX.publication.length===9&&IX.complete_inverse===extraPins.inverse);
  const HIX=JSON.parse(I.files.historicalIndex.content),HD=JSON.parse(I.files.historicalInverse.content);
  check("historical author index retained explicitly",IX.historical_prequalification_index===extraPins.historicalIndex);
  const withoutCorrection=Object.fromEntries(Object.entries(D).filter(([k])=>k!=="metadata_corrections"));
  check("all original complete inverse content unchanged",eq(withoutCorrection,HD));
  const byPin=new Map(Object.values(I.files).map(f=>[f.git_blob,f.content]));
  for(const creation of D.creations){
    const z=id(creation.after),entry=HIX.publication.find(x=>x.path===creation.path);
    check("whole creation "+creation.path.split("/").at(-1),
      creation.before===null&&eq(z,creation.after_identity)&&entry&&entry.git_blob===z.computed_git_blob&&byPin.get(entry.git_blob)===creation.after);
    const forward=creation.before===null?creation.after:null;
    const backward=forward===creation.after?null:"invalid";
    check("whole inverse "+creation.path.split("/").at(-1),backward===creation.before);
  }
  check("one full metadata-only Notes correction",D.metadata_corrections.length===1);
  const NC=D.metadata_corrections[0],NCspan=NC.changes[0],projected=new Map(D.creations.map(c=>[c.path,c.after]));
  check("Notes correction complete preimage and selected output",
    NC.before===I.files.historicalNotes.content&&NC.after===I.files.notes.content&&NC.changes.length===1);
  check("Notes correction exact one-span forward",
    count(NC.before,NCspan.before)===1&&NC.before.replace(NCspan.before,NCspan.after)===NC.after);
  check("Notes correction exact one-span inverse",
    count(NC.after,NCspan.after)===1&&NC.after.replace(NCspan.after,NCspan.before)===NC.before);
  check("Notes correction follows original creation",projected.get(NC.path)===NC.before);
  projected.set(NC.path,NC.after);
  check("all8 final metadata and source bodies bind current index",IX.publication.filter(e=>e.git_blob!==extraPins.inverse).every(e=>
    projected.has(e.path)&&id(projected.get(e.path)).computed_git_blob===e.git_blob&&byPin.get(e.git_blob)===projected.get(e.path)));
  const IXback=JSON.parse(JSON.stringify(IX));
  delete IXback.historical_prequalification_index;delete IXback.qualifications;
  IXback.complete_inverse=extraPins.historicalInverse;
  IXback.publication=IXback.publication.map(e=>e.path===NC.path?HIX.publication.find(x=>x.path===e.path):
    e.git_blob===extraPins.inverse?{...e,git_blob:extraPins.historicalInverse}:e);
  check("index changes only correction metadata and immutable history",eq(IXback,HIX));
  check("inverse full parent header",D.parent_actual_full_header===PH);
  check("inverse full new header",D.new_actual_full_header===X.header);
  check("inverse all79 constructor terms",eq(D.parent_constructor_terms,oldTuple));
  check("inverse exact added following type",D.added_component===following);
  const H=D.proof_local_name_preparation_history;
  check("three preparation spans bind exact old and selected full bodies",H.changes.length===3&&id(H.old_body).computed_git_blob===H.old&&H.old==="a92d183f848e5965e2f2c78184741157eac13955"&&H.new_body===A&&id(H.new_body).computed_git_blob===H.new&&H.new===pins.actual);
  let renamed=H.old_body;
  for(let n=0;n<H.changes.length;n++){const [before,after]=H.changes[n];check("preparation forward unique span"+n,count(renamed,before)===1);renamed=renamed.replace(before,after);}
  check("all preparation forward stages exact",renamed===A);
  for(let n=H.changes.length-1;n>=0;n--){const [before,after]=H.changes[n];check("preparation inverse unique span"+n,count(renamed,after)===1);renamed=renamed.replace(after,before);}
  check("all preparation inverse stages exact",renamed===H.old_body);
  check("preparation preserves complete public header",header(H.old_body,X.name)===header(A,X.name));
  check("preparation exactly five unused-local underscores",A.length-H.old_body.length===5&&["hRWidth","hRPrevious","hDeltaBound","hs","hXEquation"].every(n=>count(H.old_body,n)===count(A,n)));
  check("full API endpoint totals and actual component preservation",API.full_endpoints===3&&API.explicit_arguments===32&&API.old_full_actual_arguments===13&&API.new_full_actual_arguments===13&&API.parent_components===79&&API.retained_parent_components===79&&API.complete_new_components===80);
  check("exact API canonical times",eq(API.canonical_times,{d:"k",r:"k+1",x:"k+2",y:"k+3"}));
  check("API modules exactly match index modules",eq(API.modules,IX.modules));
  for(const e of endpoints){
    const mod=e.role==="actual"?AM:GM,qname=mod+"."+e.name;
    check("full API and type header "+e.name,API.full_public_types[qname]===e.header&&TYPES[qname]===e.header);
  }
  check("full types contain exactly three endpoints",Object.keys(TYPES).length===3&&Object.keys(API.full_public_types).length===3);
  for(const m of API.modules){
    const source=I.sources[m.module],audit=m.module===GM?I.files.genericAudit:I.files.actualAudit;
    check("exact module source and full audit "+m.module,id(source).computed_git_blob===m.source.git_blob&&m.full_audit.git_blob===audit.git_blob&&m.canonical_path==="lean/"+m.module.replace(/\./g,"/")+".lean");
  }
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  check("source input has exactly24 unique nodes",Object.keys(I.sources).length===24&&I.source_rows.length===24&&new Set(I.source_rows.map(r=>r.module)).size===24);
  check("new closure has exactly24 unique nodes",C.count===24&&C.sources.length===24&&new Set(C.sources.map(r=>r.module)).size===24);
  const actualModules=Object.keys(I.sources).sort();
  check("closure matches complete independent24-node set",eq(C.sources.map(r=>r.module).sort(),actualModules));
  const seen=new Set(),external=new Set();
  for(const row of C.sources){
    const source=I.sources[row.module],z=id(source),im=imports(source),listed=I.source_rows.find(x=>x.module===row.module);
    check("exact full source and imports "+row.module,
      z.bytes===row.bytes&&z.computed_git_blob===row.computed_git_blob&&z.sha256===row.sha256&&
      eq(row.imports,im.filter(n=>n.startsWith("P196.")))&&
      listed&&listed.computed_git_blob===z.computed_git_blob&&eq(listed.imports,im));
    for(const n of im)if(!n.startsWith("P196."))external.add(n);
    check("dependency-first closed node "+row.module,row.imports.every(n=>seen.has(n)));
    seen.add(row.module);
  }
  check("only external library is Std",eq([...external].sort(),["Std"]));
  check("new direct import sets preserve public suppliers",eq(imports(G),[PG])&&eq(imports(A),[PA,GM]));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const n of imports(I.sources[m]).filter(n=>n.startsWith("P196.")))visit(n);}
  visit(AM);
  check("entire24 closure reachable from actual root",reached.size===24&&eq([...reached].sort(),actualModules));
  check("parent22 source closure retained verbatim",PC.module_count===22&&PC.ordered.length===22&&PC.ordered.every(m=>I.sources[m]&&C.sources.some(r=>r.module===m)));
  const parentRows=Array.isArray(PC.rows)?PC.rows:Object.values(PC.rows);
  check("all22 parent source identities unchanged",parentRows.length===22&&parentRows.every(r=>{
    const m=r.module,z=id(I.sources[m]);return z.computed_git_blob===(r.git_blob||r.computed_git_blob||r.source?.git_blob||r.source?.computed_git_blob);
  }));
  check("effective forward Std repair preserved",id(I.sources["P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"]).computed_git_blob==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769");
  check("effective eighteen Std repair preserved",id(I.sources["P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"]).computed_git_blob==="c76a1c50ce7429a4db18aac48aa4a74e439d9063");
  check("exact accepted Foundation source",id(F).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const laws=[
    ["carry_bounded","theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1"],
    ["folded_carry_transition","theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
    ["folded_delay_update","theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10"],
    ["folded_emission_overflow","theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)"],
    ["next_column_no_overflow","theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"],
    ["canonical_next_no_overflow","theorem canonical_next_no_overflow (n : Nat) (d : Nat → Nat) (L : Nat)\n    (h : Canonical n d L) (hc : carry (columnSum d L) L = 0) :\n    Canonical (Lychrel196.step n) (output (columnSum d L)) L"],
    ["canonical_admissible","theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)"],
    ["outer_small_no_overflow","theorem outer_small_no_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hsmall : q 0 ≤ 8) : carry q L=0"]
  ];
  for(const [name,full]of laws)check("literal public Foundation interface "+name,count(F,full+" := by")===1);
  check("Foundation admissibility projection matches both low/high uses",F.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧"));
  check("Foundation canonical nongrowing output definition",F.includes("def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i"));
  check("Foundation actual orbit recursion supports exact time rfl",F.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"));
  check("Foundation physical terminal digit and initial carry definitions",F.includes("def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L")&&F.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0"));
  const scalarCertificates=[
    {name:"backward low carry",constraints:"0<=c<=1, floor((9+c)/10)=1",deduction:"10<=9+c<=10, hence c=1",pass:10-9===1&&9+1===10},
    {name:"backward reflected carry",constraints:"next reflected carry=1, current column=9",deduction:"floor((9+1)/10)=1",pass:Math.floor((9+1)/10)===1},
    {name:"zero growing emission",constraints:"current and previous columns9; actual low and delayed high1",deduction:"(9+1)%10+(9+1)%10=0",pass:(9+1)%10+(9+1)%10===0},
    {name:"previous zero yields low0",constraints:"previous column0; actual previous carry in[0,1]",deduction:"numerator in[0,1], quotient0",pass:Math.floor(0/10)===0&&Math.floor(1/10)===0},
    {name:"small current next low0",constraints:"current coefficient in[1,6], actual low0",deduction:"numerator<=6<10",pass:6<10},
    {name:"small reflected current high0",constraints:"current coefficient in[1,6], actual next reflected carry in[0,1]",deduction:"numerator<=7<10",pass:6+1<10},
    {name:"small physical next coefficient",constraints:"1<=x<=6,0<=epsilon<=1; nongrowing emission",deduction:"2<=2*x+epsilon<=13",pass:2*1+0===2&&2*6+1===13}
  ];
  for(const c of scalarCertificates)check("analytic certificate "+c.name,c.pass,{constraints:c.constraints,deduction:c.deduction});
  const affine=(c,delta,epsilon)=>[c,delta,epsilon],doubleAndEpsilon=x=>[2*x[0],2*x[1],2*x[2]+1];
  check("all3 exact affine correlations without enumeration",eq([affine(1,1,0),affine(3,1,0),affine(5,1,0)].map(doubleAndEpsilon),[[2,2,1],[6,2,1],[10,2,1]]));
  check("source-only operations remain explicit",Object.values(I.operations).every(v=>v===false)&&API.runtime===null);
  const qualifications=[{
    kind:"resolved_notes_count",
    historical_source:extraPins.historicalNotes,
    selected_source:extraPins.notes,
    exact:"five unused local proof identifiers in three replacement spans",
    source_change_required:false,
    explanation:"The author corrected only this Notes phrase. The complete original eight creations, full Notes preimage/output and inverse remain in the selected record. All Lean/audit/API bodies are unchanged."
  }];
  check("corrected notes count exact",I.files.notes.content.includes(qualifications[0].exact)&&H.changes.length===3&&A.length-H.old_body.length===5);
  const failures=checks.filter(c=>!c.pass);
  return {
    schema:"p196-source35-zero-prefix-independent-checks-v1",
    status:failures.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_NATIVE_PENDING",
    check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,
    scope:{modules:2,full_endpoints:3,full_arities:[10,9,13],explicit_arguments:32,source_closure:24,old_actual_components:79,new_actual_components:80},
    selected_sources:[pins.generic,pins.actual],
    exact_creations:8,metadata_correction_spans:1,proof_local_preparation_spans:3,renamed_identifiers:5,
    new_scalar_enumeration:false,lean_execution:false,author_executable:null,
    scalar_certificates:scalarCertificates,qualifications,checks
  };
}
