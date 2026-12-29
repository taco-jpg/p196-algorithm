function inspect(i, identity) {
  const parts=eval("("+i.extractors.parts+")");
  const unparen=eval("("+i.extractors.unparen+")");
  const split=eval("("+i.extractors.split+")");
  const norm=s=>s.replace(/\s+/g," ").trim();
  const examples=s=>[...s.matchAll(/^example\b/gm)].map(m=>parts(s.slice(m.index),"example"));
  const publicNames=s=>[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
  const count=h=>{let d=0,st=-1,n=0;for(let j=0;j<h.length;j++){if(h[j]==="("){if(d===0)st=j+1;d++;}if(h[j]===")"){d--;if(d===0){const x=h.slice(st,j);n+=x.slice(0,x.indexOf(":")).trim().split(/\s+/).length;}}}return n;};
  const b=i.bodies,checks=[], ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
  const rawName="physical_terminal_nine_four_sixth_ports",actualName="actual196000_terminal100_nine_four_sixth";
  const r=parts(b.raw,"theorem "+rawName),a=parts(b.actual,"theorem "+actualName),ra=examples(b.rawAudit),aa=examples(b.actualAudit);
  const p=parts(b.parent,"theorem actual196000_terminal100_nine_thirteen_seven_sixth"),pa=examples(b.parentAudit);
  for(const k of ["raw","rawAudit","actual","actualAudit"])ck("exact selected "+k,identity(b[k]).computed_git_blob===i.selection[k],identity(b[k]));
  ck("only the two selected public endpoints",JSON.stringify(publicNames(b.raw))===JSON.stringify([rawName])&&JSON.stringify(publicNames(b.actual))===JSON.stringify([actualName]),{raw:publicNames(b.raw),actual:publicNames(b.actual)});
  ck("full13/21 binder counts",count(r.header)===13&&count(a.header)===21,{raw:count(r.header),actual:count(a.header)});
  ck("all four audit example headers are complete",ra.length===2&&aa.length===2&&ra.every(x=>norm(x.header)===norm(r.header))&&aa.every(x=>norm(x.header)===norm(a.header)),{raw_examples:ra.length,actual_examples:aa.length});
  ck("full named physical audit",norm(ra[0].result)===norm(r.result),{result:r.result.trim()});
  ck("full named actual audit",norm(aa[0].result)===norm(a.result),{result_characters:a.result.trim().length});
  const expand=(s,g,N)=>s.replace("TerminalFourthMap "+g+" "+N,"((fun (g : Nat → Nat) (N : Nat) =>\n  "+i.definitions.map+") "+g+" "+N+")")
    .replace("NineOrdinaryFourth "+g+" "+N,"((fun (g : Nat → Nat) (N : Nat) =>\n  "+i.definitions.ordinary+") "+g+" "+N+")")
    .replace("NineFourSixthPorts "+g+" "+N,"((fun (g : Nat → Nat) (N : Nat) =>\n  "+i.definitions.profile+") "+g+" "+N+")");
  ck("entire expanded physical audit",norm(expand(r.result,"g","N"))===norm(ra[1].result),{profile_fields:(i.definitions.profile.match(/∧/g)||[]).length+1});
  ck("original21 header remains literal",a.header===p.header,{new_actual_inputs:0});
  const [oldNamed,newNamed]=split(a.result),[oldExpanded,newExpanded]=split(aa[1].result);
  ck("entire named original21 parent retained literally",oldNamed===p.result.trim(),{characters:oldNamed.length});
  ck("entire expanded original21 parent retained literally",oldExpanded===pa[1].result.trim(),{characters:oldExpanded.length});
  ck("entire new actual profile expands exactly",norm(expand(newNamed,"(columnSum g W)","W"))===norm(newExpanded),{appended_named_characters:newNamed.length,appended_expanded_characters:newExpanded.length});
  const prior=parts(b.ordinarySupplier,"theorem physical_terminal_nine_ordinary_fourth");
  ck("whole physical ordinary/map parent retained",split(r.result)[0]===prior.result.trim(),{prior_inputs:count(prior.header),whole_prior:prior.result.trim()});
  ck("twenty correlated profile clauses match source definition",
    i.definitions.profile===b.raw.split("def NineFourSixthPorts")[1].split(": Prop :=")[1].split("\nprivate theorem")[0].trim()&&
    (i.definitions.profile.match(/∧/g)||[]).length===19,
    {value_clauses:5,ordinary_carry_clauses:6,reflected_carry_clauses:9});
  ck("no added later-low or palindrome input",
    !/\(hD[3456]\b|\(hpal\b/.test(a.header)&&!/\(hD[3456]\b|\(hpal\b/.test(r.header))&&
    !b.actual.includes("terminal_fourth_low_of_global_hit"),
    {actual_inputs:"original21",low_premise:"D2 only",earliest_hit:false});
  ck("width5 is rejected before using active column5",
    b.raw.includes("have hSym := hg.2.2.2.1 0 hg.1")&&b.raw.includes("(10 : Nat) = 4")&&
    b.raw.indexOf("have hN6 := four_branch_width")<b.raw.indexOf("next_indices N hN6"),
    {original_raw_width:5,derived_width:6,reflection:"G0=G4 atN5"});
  ck("G5 upper bound is the actual admissible field",
    b.raw.includes("(hg.2.2.1 5 h5N)")&&b.raw.includes("(a x A : Nat) (ha : a ≤ 18)"),
    {bound:"G5≤18",active_index:"5<N"});
  ck("E5=9 is explicitly excluded before selecting14",
    b.raw.includes("have hNotNine : e ≠ 9")&&b.raw.includes("have hYOne : y = 1")&&b.raw.includes("have hBZero : b = 0")&&
    b.raw.includes("obtain ⟨hE5, hB5Before⟩ := fourteen_selected"),
    {neutral_case_retained_until_contradiction:true});
  ck("ordinary and reflected carry arguments use exact SAME rows",
    b.raw.includes("hLowG6 hBackG6")&&b.raw.includes("g e N (N + 1) 5 hg he rfl h5N hcG")&&
    b.raw.includes("(fun _i _hi => rfl)"),
    {input:"originalG",output:"nextColumnsG",start:5,input_width:"N",output_width:"N+1"});
  const dual=parts(b.acceptedDualSource,"theorem growing_zero_low_nine_output_reverse_zero");
  ck("accepted dual-nine full14 API matches supplied state",count(dual.header)===14&&
    dual.header.includes("(hLow : carry q (start + 1) = 0)")&&
    dual.header.includes("(hBackQ : carry q (K - (start + 1)) = 1)")&&
    norm(dual.result)==="carry f (L - (start + 1)) = 0",
    {inputs:count(dual.header),result:dual.result.trim()});
  ck("output reverse carry is normalized by the exact width equation",
    b.raw.includes("N + 1 - 6 = N - 5")&&
    b.raw.includes("simpa only [Nat.reduceAdd, hNext6] using hReturn"),
    {raw_output:"carryE((N+1)-(5+1))",selected_output:"carryE(N-5)"});
  ck("no recurrence is copied or redefined",
    !publicNames(b.raw).includes("growing_zero_low_nine_output_reverse_zero")&&
    !b.raw.includes("induction ")&&b.raw.includes("have hReturn := growing_zero_low_nine_output_reverse_zero"),
    {existing_provider_consumed:true});
  ck("actual D2 is transported through entire original three-step map",
    b.actual.includes("have hIter : iterPairs q W 3 = (W + 1, rawD)")&&
    b.actual.includes("hContract.2.1.2.2.1 2 h2Z")&&
    b.actual.includes("hMap2.symm ▸ hD2"),
    {input_clock:"T-3",terminal_clock:"T",map_coordinate:2});
  ck("complete original core projection chain is retained",
    b.actual.includes("have hFollowing := hOld.1.1.1")&&
    b.actual.includes("have hSpatial := hExit.1")&&
    b.actual.includes("have hBase := hSpatial.1.1.1")&&
    b.actual.includes("hBase.1.1.1")&&b.actual.includes("have hWL : W = L := hSpatial.2.1"),
    {prior_projection_peer:i.prior_independent_peers.parent});
  ck("full axiom request inventory",
    b.rawAudit.includes("#print axioms P196.Direct196Nongrowth.TerminalNineFourSixthPorts."+rawName)&&
    b.actualAudit.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100NineFourSixth."+actualName)&&
    (b.rawAudit.match(/^#print axioms /gm)||[]).length===1&&(b.actualAudit.match(/^#print axioms /gm)||[]).length===1,
    {public_endpoints:2});
  ck("no admission escape or disabled warning guard",
    [b.raw,b.actual,b.rawAudit,b.actualAudit].every(s=>!/\b(sorry|admit|axiom|unsafe|native_decide)\b|set_option\s+(?:warningAsError|linter\.[^\s]+)\s+false/.test(s)),
    {files:4});
  ck("strict source options retained",
    [b.raw,b.actual].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 400000")),
    {autoImplicit:false,Elab_async:false,maxHeartbeats:400000});
  const receipt=JSON.parse(b.acceptedDualReceipt);
  ck("exact accepted dual source/object/three-stage receipt",
    receipt.status==="PASS"&&receipt.source.identity.git_blob==="68929025d6c503e3f27b7f4cfcdfd5ba4d421804"&&
    receipt.audit.identity.git_blob==="52b60ee25f238017476e953d75ccc6d92edcca69"&&
    receipt.object.identity.git_blob==="c88d071f199abd152769a0180f6a1d0d943b3bbd"&&
    receipt.stages.length===3&&receipt.stages.every(s=>s.returncode===0),
    {receipt:identity(b.acceptedDualReceipt).computed_git_blob,selected_source:receipt.source.identity.git_blob,accepted_replays_here:0});
  return {schema:"p196.g9-four-sixth-independent-first.v1",checks,passed:checks.filter(c=>c.pass).length,total:checks.length,failed:checks.filter(c=>!c.pass).map(c=>c.name),native_calls:0,lean_parser_calls:0,finite_arithmetic_enumerations:0,author_observer_replays:0};
}
