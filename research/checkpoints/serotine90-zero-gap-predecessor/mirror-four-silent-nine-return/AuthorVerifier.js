function verifyMirrorFourPacket(input) {
  const U=Function(input.utility_factory)(),id=s=>U.rawIdentity(U.utf8Encode(s));
  const H=Function(input.logic_helpers+";return {splitHeader,argumentsOf,imports,facts,tupleNames};")();
  const checks=[];
  function ck(name,pass,details){if(!pass)throw Error(name);checks.push({name,pass:true,...(details?{details}:{})});}
  const inv=input.inverse,files={},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  ck("nine complete creation pairs",inv.files.length===9);
  for(const p of inv.files){
    ck("creation identity "+p.label,p.before===""&&same(id(p.before),p.before_identity)&&same(id(p.after),p.after_identity));
    ck("forward inverse offsets "+p.label,p.forward_offset===0&&p.inverse_offset===0);
    files[p.label]=p.after;
  }
  ck("three complete header pairs",inv.header_correspondences.length===3);
  for(const p of inv.header_correspondences){
    ck("header identities "+p.label,same(id(p.before),p.before_identity)&&same(id(p.after),p.after_identity)&&p.forward_offset===0&&p.inverse_offset===0);
  }
  const api=JSON.parse(files["PublicAPI.json"]),types=JSON.parse(files["FullTypes.json"]),closure=JSON.parse(files["ImportClosure.json"]),scope=JSON.parse(files["NoveltyScope.json"]);
  const generic=files["ZeroGapMirrorFourSilentNineSuccessor.lean.txt"],actual=files["ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.lean.txt"];
  ck("two roots and endpoints",api.fresh_modules===2&&api.full_endpoints===2&&api.endpoints.length===2);
  ck("exact20/9 arities",same(api.endpoints.map(e=>e.arity),[20,9])&&api.total_explicit_arguments===29);
  const actualRow=api.endpoints[1],genericRow=api.endpoints[0];
  for(let n=0;n<2;n++){
    const r=api.endpoints[n],src=n?actual:generic,audit=files[n?"ImportedActualAudit.lean.txt":"ImportedGenericAudit.lean.txt"];
    ck("source identity "+r.role,same(id(src),r.source));
    ck("audit identity "+r.role,same(id(audit),r.audit));
    ck("literal full source header "+r.role,src.includes(r.full_header+" := by"));
    ck("literal full audit header "+r.role,audit.includes(r.full_example_header+" := by"));
    ck("arity parser "+r.role,same(H.argumentsOf(r.full_header),r.explicit_arguments)&&r.arity===r.explicit_arguments.length);
    ck("result parser "+r.role,H.splitHeader(r.full_header).result===r.full_result);
    ck("full-type identity "+r.role,types.endpoints[n].full_header===r.full_header&&types.endpoints[n].full_result===r.full_result&&types.endpoints[n].full_example_header===r.full_example_header);
    ck("audit direct full call "+r.role,audit.includes("exact "+r.theorem_name+" "+r.explicit_arguments.join(" ")));
    ck("audit namespace "+r.role,audit.includes("open "+r.module));
    ck("no extra or missing theorem "+r.role,(src.match(/^theorem /gm)||[]).length===1);
    ck("unchanged declaration limits "+r.role,src.includes("set_option maxRecDepth 100000")&&src.includes("set_option maxHeartbeats 4000000"));
    ck("no unsafe proof mechanism "+r.role,!/\bsorry\b|\baxiom\s|native_decide|\bunsafe\s/.test(src));
  }
  ck("exact generic caller list",same(genericRow.explicit_arguments,["v","q","p","d","V","W","i","hv","hq","hp","hvG","hqNG","hpNG","hWidth","hvq","hqp","hpd","hProfile","hFour","hNextNine"]));
  ck("exact actual caller list",same(actualRow.explicit_arguments,["k","d","W","hd","hW","h0","h1","h2","h3"]));
  const sources=input.sources,done=new Set(),visiting=new Set(),ordered=[];
  function visit(m){
    if(m==="Std"||done.has(m))return;
    ck("closure source "+m,typeof sources[m]==="string"&&sources[m].length>0);
    ck("acyclic dependency "+m,!visiting.has(m));visiting.add(m);
    for(const d of H.imports(sources[m]))visit(d);
    visiting.delete(m);done.add(m);ordered.push(m);
  }
  for(const root of closure.roots)visit(root);
  ck("exact21-node closure",ordered.length===21&&same(ordered,closure.ordered)&&closure.missing.length===0);
  for(const r of closure.rows)ck("source and import pin "+r.module,same(id(sources[r.module]),{bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256})&&same(H.imports(sources[r.module]),r.imports));
  ck("fresh source map generic",sources[genericRow.module]===generic);
  ck("fresh source map actual",sources[actualRow.module]===actual);
  for(const [name,definition] of Object.entries(api.full_support_definitions)){
    ck("nonempty literal support "+name,definition.length>30&&Object.values(sources).some(s=>s.includes(definition)));
    ck("full-type support "+name,types.support[name]===definition);
  }
  ck("17 correlated successor conjuncts",H.facts(api.full_support_definitions.MirrorFourSilentNextProfile.split(":=")[1])===17);
  ck("complete given profile retained",genericRow.full_result==="MirrorFirstDepartureProfile v q p d V W i ∧\n      MirrorFourSilentNextProfile v q p V W i");
  const parent=sources["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"];
  const parentHeader=inv.header_correspondences[1].before;
  ck("parent complete header exact",parent.includes(parentHeader+" := by"));
  ck("parent result literal retained",api.retention.old_actual_result===H.splitHeader(parentHeader).result);
  const renamed=parentHeader.replace(inv.derivation.actual_name_replacement.before,inv.derivation.actual_name_replacement.after);
  ck("only name plus appended pointwise fact",actualRow.full_header===renamed+inv.derivation.appended_actual_clause);
  ck("generic full header correspondence",inv.header_correspondences[0].before===genericRow.full_header&&inv.header_correspondences[0].after===genericRow.full_example_header);
  ck("actual full header correspondence",inv.header_correspondences[2].before===actualRow.full_header&&inv.header_correspondences[2].after===actualRow.full_example_header);
  ck("67 to68 exact facts",H.facts(api.retention.old_actual_result)===67&&H.facts(actualRow.full_result)===68&&api.retention.old_facts===67&&api.retention.new_facts===68);
  const oldTuple=H.tupleNames(parent,"exact"),obtain=H.tupleNames(actual,"obtain"),ret=H.tupleNames(actual,"exact");
  ck("same78 acquired components",oldTuple.length===78&&same(oldTuple,obtain)&&same(oldTuple,inv.derivation.unchanged_parent_tuple));
  ck("same78 retained and one appended",ret.length===79&&same(ret.slice(0,78),oldTuple)&&ret[78]==="hMirrorFour");
  ck("one actual parent call",(actual.match(/\.actual196_five_two_seven_nine_mirror_first_departure/g)||[]).length===1);
  ck("one raw SAME-row call",(actual.match(/\(mirror_four_silent_nine_successor/g)||[]).length===1&&actual.includes("hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd"));
  ck("no new canonical row construction",!actual.includes("canonical_exists")&&!actual.includes("representation_next")&&!actual.includes("let d :"));
  ck("no new caller age",!H.splitHeader(actualRow.full_header).binders.includes("hk")&&actual.includes("k d W hd hW h0 h1 h2 h3"));
  ck("universal exact existing point",api.retention.new_fact.startsWith("(∀ j : Nat,")&&api.retention.new_fact.includes("MirrorFirstDepartureProfile (columnSum v V)")&&actual.includes("intro j hMirrorProfile hFour hFollowingNine"));
  const gneed=[
    "have hCuts := hProfile","dsimp only [MirrorFirstDepartureProfile] at hCuts",
    "hRoom, _, _, hAlphaBound, hBetaBound, hGammaBound",
    "carry q (W-(i+1)) = 1 ∧ carry p (W-(i+1)) = 1",
    "have hVPreviousReflect : V-1-i = V-(i+1)",
    "have hVReflect : V-1-(i+1) = V-(i+2)",
    "have hWReflect : W-1-(i+1) = W-(i+2)",
    "extended v V (V-(i+1)) = 4 + carry v (V-(i+1))",
    "rw [hvq (i+1) hjW, hVL, hDelay] at hEmission",
    "have hQLNextOne : carry q (i+2) = 1",
    "rw [hqp (i+1) hjW, hNextIndex, hQLNextOne, hQHighOne, hQL, hWReflect] at hQP",
    "rw [hpd (i+1) hjW, hNextNine, hNextIndex, hPHighOne, hPLowZero, hWReflect] at hPD",
    "have hPHNextOne : carry p (W-(i+2)) = 1",
    "have hPCases : p (i+1) = 9 ∨ p (i+1) = 14",
    "have hQCases : q (i+1) = 14 ∨ q (i+1) = 16",
    "have hQFourteen : q (i+1) = 14",
    "have hPNine : p (i+1) = 9",
    "have hQHNextZero : carry q (W-(i+2)) = 0",
    "have hGammaOne : carry v (V-(i+1)) = 1",
    "have hVNextNine : v (i+1) = 9",
    "rw [hGammaOne, hVNextNine] at hVHigh",
    "have hNewRoom : i+2 < V",
    "rw [hEnd] at hVLNextZero",
    "have hOrdinary : NineCorridorState v q p V W (i+2)",
    "exact ⟨hProfile, hNewRoom, hVNextNine, hQFourteen, hPNine"
  ];
  for(const t of gneed)ck("physical proof anchor "+t,generic.includes(t));
  for(const n of ["hVBound","hQBound","hPBound","hDeltaBound","hEtaBound","hThetaBound","hVLNextBound","hQLNextBound","hPLNextBound"])
    ck("explicit bounded atom "+n,generic.includes("have "+n+" :="));
  for(const [name,count] of [["folded_delay_update",1],["folded_emission_overflow",1],["folded_carry_transition",6],["next_column_no_overflow",2],["carry_bounded",6]])
    ck("Foundation law count "+name,(generic.match(new RegExp("\\b"+name+"\\b","g"))||[]).length===count);
  ck("six low reflected normalizations",generic.includes("rw [hNextIndex, hVL] at hVLow")&&generic.includes("rw [hVReflect] at hVHigh")&&generic.includes("rw [hNextIndex, hQL] at hQLow")&&generic.includes("rw [hWReflect, hQHighOne] at hQHigh")&&generic.includes("rw [hNextIndex, hPLowZero] at hPLow")&&generic.includes("rw [hWReflect, hPHighOne] at hPHigh"));
  ck("scope20/9 and retained counts",scope.generic_inputs===20&&scope.actual_inputs===9&&scope.old_facts===67&&scope.new_facts===68&&scope.old_tuple_components===78&&scope.new_tuple_components===79);
  ck("no scalar census or native action",scope.scalar_enumeration===0&&scope.native_executions===0&&scope.provider_acquisitions===0&&scope.ref_writes===0&&scope.new_actual_orbit_experiments===0);
  ck("parent peer binding",closure.parent_peer==="124c3bc05c3c27f100011788aa027c0cf9add40e"&&closure.silent14_peer==="4911b6186866ab1f20f360aa597071789405b9de");
  ck("143-comment bounded novelty",scope.novelty.comments===143&&scope.novelty.exact_public_supplier_found===false);
  ck("R129 comparison source exact",id(input.comparison_source).computed_git_blob==="3b0a25cee37268b48613ea46b5006e5f18929d95");
  for(const h of scope.novelty.inspected_comparison.public_headers)ck("literal comparison header "+h.slice(0,h.indexOf("\n")),input.comparison_source.includes(h+" := by"));
  ck("genuine extra-edge distinction",input.comparison_source.includes("(hEPrevious : e (k-1)=3+9*carry e (E-(k-1)))")&&generic.includes("(hFour : v i = 4)"));
  ck("no following or palindrome caller",!genericRow.full_header.includes("Palindrome")&&!genericRow.full_header.includes("(r :")&&!actualRow.full_header.includes("hfirst"));
  return {schema:"p196-mirror-four-silent-return-author-checks-v1",status:"PASS_SOURCE_ONLY",count:checks.length,checks,
    qualification:"Full source/type/audit/closure/inverse and algebra-equation correspondence checks; no Lean execution, scalar census, orbit search or native claim."};
}
