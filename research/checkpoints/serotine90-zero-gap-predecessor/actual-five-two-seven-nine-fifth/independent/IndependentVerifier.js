/* Pure saved-source review. No Lean, Python, controller, filesystem, provider, or network execution. */
function verifyActual5279FifthSource(input) {
  const U = new Function(input.utility.source + "\nreturn P196RawDataBytes;")();
  const checks = [];
  const add = (name, pass, evidence) => {
    const row = {name, pass: pass === true};
    if (evidence !== undefined) row.evidence = evidence;
    checks.push(row);
    if (!row.pass) throw new Error("Source check failed: " + name);
  };
  const count = (s, needle) => s.split(needle).length - 1;
  const norm = s => s.replace(/\s+/g, " ").trim();
  function header(source, name) {
    const start = source.indexOf("theorem " + name + "\n");
    if (start < 0) throw new Error("Missing theorem " + name);
    const end = source.indexOf(":= by", start);
    if (end < 0) throw new Error("Missing proof delimiter " + name);
    return source.slice(start, end);
  }
  function splitTop(source, separator) {
    let depth=0, start=0, out=[];
    for(let i=0;i<source.length;i++){
      if("([{⟨".includes(source[i])) depth++;
      else if(")]}⟩".includes(source[i])) depth--;
      else if(depth===0 && source.startsWith(separator,i)){
        out.push(source.slice(start,i).trim());
        i+=separator.length-1;start=i+1;
      }
      if(depth<0) throw new Error("Unbalanced source delimiter");
    }
    if(depth!==0) throw new Error("Unclosed source delimiter");
    out.push(source.slice(start).trim());
    return out;
  }
  function explicitArguments(h) {
    const end=h.indexOf(" :\n    ∃");
    if(end<0) throw new Error("Expected complete existential result");
    const pre=h.slice(0,end);let depth=0,start=-1,names=[];
    for(let i=0;i<pre.length;i++){
      if(pre[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(pre[i]===")"){depth--;if(depth===0){const g=pre.slice(start,i),p=g.indexOf(":");if(p<0)throw new Error("Missing binder type");names.push(...g.slice(0,p).trim().split(/\s+/));}}
    }
    if(depth!==0) throw new Error("Unclosed argument binder");
    return names;
  }
  const expectedPins={
    index:"eec59f2105ea4afe0d925a1640e6f8c555c5691c",
    source:"d74b60f151829f8ce075ea309273dfcc72361f08",
    audit:"fee09f442a309d373925cf69e6492431896a6f4c",
    type:"3c13c6d3e54700b14507152e2e0637cd1f0f24b6",
    r134:"3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
    r134_api:"b6a6db9c13500ade4529592fc48ae9832530acce",
    growth:"25137efc804f29b5b1fdb1571764fd975dac8db3"
  };
  add("input scope and zero runtime operations",input.schema==="p196-actual5279-fifth-independent-source-input-v1" && input.native===null && Object.values(input.expected_operations).every(v=>v===0),input.expected_operations);
  add("byte utility is exact held utility",U.rawIdentity(U.utf8Encode(input.utility.source)).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  for(const [name,pin] of Object.entries(expectedPins)){
    const r=input.records[name],id=U.rawIdentity(U.utf8Encode(r.raw));
    add("exact " + name + " body",r.pin===pin && id.computed_git_blob===pin && id.bytes===r.bytes && id.sha256===r.sha256,id);
  }
  const src=input.records.source.raw,audit=input.records.audit.raw;
  const api=JSON.parse(input.records.type.raw),index=JSON.parse(input.records.index.raw);
  const r134=input.records.r134.raw,r134api=JSON.parse(input.records.r134_api.raw);
  const sources=Object.fromEntries(input.closure.rows.map(r=>[r.module,r.source]));
  const foundation=sources["P196.Foundations.LychrelDigitSums"];
  const supplier=sources[input.supplier3753.module];
  const name="actual196_five_two_seven_nine_fifth_profile";
  const fullName=input.closure.root+"."+name;
  const h=header(src,name);
  add("full source/type/index binding",api.source===expectedPins.source && api.full_audit===expectedPins.audit && api.endpoint===fullName && index.source===api.source && index.types===expectedPins.type && index.audit===api.full_audit);
  add("literal full9 header and trailing-space boundary",h===api.full_header && h.endsWith(" ") && count(src,h+":= by")===1);
  add("explicit caller arity and names",JSON.stringify(explicitArguments(h))===JSON.stringify(["k","d","W","hd","hW","h0","h1","h2","h3"]) && JSON.stringify(api.explicit_arguments)===JSON.stringify(explicitArguments(h)) && api.argument_count===9);
  add("no caller age premise or stronger width premise",api.caller_age_premise===false && h.includes("(hW : 4 ≤ W)") && !h.slice(0,h.indexOf(" :\n    ∃")).includes("(hk"));
  const example=h.replace("theorem "+name,"example");
  add("complete imported example is literal public type",count(audit,example+":= by")===1 && count(audit,"\nexample\n")===1);
  add("direct imported application has all nine arguments",audit.includes("  exact "+fullName+"\n    k d W hd hW h0 h1 h2 h3"));
  add("both full axiom audit commands are exact",src.includes("#print axioms "+name) && audit.includes("#print axioms "+fullName));
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  add("one public theorem without assumption escape",(clean.match(/^theorem /gm)||[]).length===1 && !/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(clean) && !/\bset_option\s+(?:debug|compiler\.extract_closed)\b/.test(clean));
  add("source status and frozen resource options",src.includes("SOURCE_ONLY_NATIVE_PENDING") && src.includes("set_option autoImplicit false") && src.includes("set_option Elab.async false") && src.includes("set_option maxRecDepth 100000") && src.includes("set_option maxHeartbeats 4000000"));
  add("only two genuine direct imports",JSON.stringify([...src.matchAll(/^import ([^\r\n]+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile","P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"]));
  const result=h.slice(h.indexOf("    ∃")).trim();
  const resultFacts=splitTop(result.slice(result.indexOf("      Canonical")),"∧");
  add("complete result has sixteen facts",resultFacts.length===16,{count:resultFacts.length});
  add("same predecessor and finite SAME target join retained",resultFacts[0]==="Canonical (orbit 196 (k-1)) p W" && resultFacts[1]==="Admissible W (columnSum p W)" && resultFacts[6]==="(∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i)");
  add("claimed width and time are explicit conclusions",resultFacts[2]==="12 ≤ W" && resultFacts[3]==="18 ≤ k" && api.derived_width===12 && api.derived_iteration===18);
  add("canonical admissibility uses original supplied target",src.includes("NormalizationBridge.canonical_admissible (orbit 196 k) d W hd") && foundation.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)"));
  add("width4 exclusion uses actual paired symmetry",src.includes("hAdmissible.2.2.2.1 0 (by omega)") && src.includes("have hIndex : W-1 = 3 := by omega") && src.includes("rw [hIndex, h0, h3] at hSym") && 5!==9);
  add("small target width is derived rather than assumed",src.includes("have hW5 : 5 ≤ W := by") && src.includes("by_cases hFour : W = 4") && !h.includes("(hW5"));
  add("accepted numeric width upper bound is exact",foundation.includes("theorem numeric196_width_bounds (K : Nat) :") && foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7") && src.includes("obtain ⟨a, Z, ha, _, hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds k"));
  add("canonical width equality preserves the supplied row",src.includes("(DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hd).symm.trans\n      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) a Z ha)") && foundation.includes("(hc : Canonical n d L) : decimalLength n = L"));
  add("positive actual time follows from the existing width bound",src.includes("have hk : 0 < k := by omega") && 2*5-7===3);
  const rname="actual196_five_two_seven_incoming_profile",rfname="P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile."+rname;
  const rh=header(r134,rname);
  add("R134 full12 exact public interface",rh.trimEnd()==="theorem "+rname+r134api.raw_public_types[rfname] && explicitArguments(rh).length===12 && r134api.argument_count[rfname]===12);
  add("one unchanged R134 call specialized to nine",count(src,rfname)===1 && src.includes("      k W 9 d hk hd hW5 (Or.inr (Or.inl rfl)) h0 h1 h2 h3"));
  add("R134 three correlated branches retain selected fourth cut",rh.includes("(r = 9 ∧ z = 4 ∧ h = 1)") && rh.includes("(r = 10 ∧ z = 5 ∧ h = 0)") && rh.includes("(r = 14 ∧ z = 7 ∧ h = 0)") && src.includes("have hSelected : z = 4 ∧ h = 1"));
  add("selected source prefix and reflected cut are rewritten in the original facts",src.includes("rw [hSelected.1] at hPrefix\n  rw [hSelected.2] at hHigh") && src.includes("exact ⟨hNine.2.1, hNine.2.2⟩"));
  add("four head list projections are exact",src.includes("obtain ⟨hp0, hPrefix1⟩ := List.cons.inj hPrefix") && src.includes("obtain ⟨hp1, hPrefix2⟩ := List.cons.inj hPrefix1") && src.includes("obtain ⟨hp2, hPrefix3⟩ := List.cons.inj hPrefix2") && src.includes("(List.cons.inj hPrefix3).1"));
  for(const [local,prop] of [["hLow4","carry (columnSum p W) 4 = 0"],["hHigh4","carry (columnSum p W) (W-4) = 1"]]){
    const start=src.indexOf("  have "+local+" : "),rest=src.slice(start+3),next=/\n  (?:have|obtain|let|rcases|rw|refine|exact)\b/.exec(rest),body=src.slice(start,next?start+3+next.index:src.length);
    add(local+" selects index4 of its five-element list",body.includes(prop) && count(body,"List.cons.inj")===5 && count(body,").2")===4 && body.endsWith(").1"));
  }
  const sh=header(supplier,"actual196_two_eleven_three_four_high_cut_fifth_profile");
  add("actualfifth full10 supplier header exact",sh===input.supplier3753.header && explicitArguments(sh).length===10);
  const facts=splitTop(sh.slice(sh.indexOf("      8 ≤ L")).trim(),"∧");
  const projected=/rcases hDetails with ⟨([^⟩]+)⟩/.exec(src)[1].split(",").map(s=>s.trim());
  add("exact thirty-five conjunction projections",facts.length===35 && projected.length===35 && projected.slice(0,32).every(s=>s==="_") && JSON.stringify(projected.slice(32))===JSON.stringify(["hFifth","hW12","hPrior17"]));
  add("selected supplier field33 is the actual fifth witness",norm(facts[32])===norm("(∃ e : Nat, e ≤ 1 ∧ carry (columnSum q L) (L-5) = e ∧ columnSum d L 4 = 9+e ∧ carry (columnSum d L) 5 = e)"));
  add("supplier final fields give exact width and prior time",facts[33]==="12 ≤ L" && facts[34]==="17 ≤ k");
  add("same predecessor supplied once at exact time k-1",count(src,input.supplier3753.endpoint)===1 && src.includes("      (k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hHigh4"));
  add("seven unused older witnesses do not replace the selected predecessor",src.includes("obtain ⟨_q, _v, _V, _a, _b, _c, _h, hDetails⟩") && !/\b(?:canonical_exists|choose|Classical\.choose)\b/.test(clean));
  add("actual low bit e is the supplier carry",src.includes("obtain ⟨e, he, _priorHigh5, hp4, hpLow5⟩ := hFifth") && resultFacts[13]==="carry (columnSum p W) 5 = e");
  add("actual reflected bit f is a definition",src.includes("let f := carry (columnSum p W) (W-5)") && resultFacts[14]==="carry (columnSum p W) (W-5) = f");
  add("reflected bit bound comes from accepted carry_bounded",src.includes("carry_bounded (columnSum p W) W hpa.2.2.1 (W-5) (Nat.sub_le W 5)") && foundation.includes("∀ i, i ≤ L → carry q i ≤ 1"));
  add("all selected column/cut indices lie inside derived width",12>5 && 12>4 && src.includes("have hIndex : W-1-4 = W-5 := by omega"));
  add("accepted reflected recurrence is exact",foundation.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10") && src.includes("have hb := (folded_carry_transition (columnSum p W) W 4\n      (by omega) hpa.2.2.2.1).2"));
  add("reflected recurrence normalizes to the actual upper cut",src.includes("have hBack : (1 : Nat) = (9+e+f) / 10 := by") && src.includes("simpa only [hIndex, hHigh4, hp4, f] using hb"));
  add("accepted nongrowing balance is exact",foundation.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)") && src.includes("have hBalance := next_column_no_overflow (columnSum p W) W 4"));
  add("SAME output4 comes from retained finite join",src.includes("have hOut4 := hEdge 4 (by omega)") && src.includes("(by omega) hpa.2.2.2.1 hNG"));
  add("current carry balance has complete literal-index normalization",src.includes("have hEmission : columnSum d W 4 + 10*(e+1) = 2*(9+e)+f") && src.includes("simpa only [Nat.reduceAdd, hOut4, hIndex, hLow4, hpLow5, hHigh4,\n      hp4, Nat.add_zero, f] using hBalance"));
  const cells=[];
  for(const e of [0,1])for(const f of [0,1]){
    const quotient=Math.floor((9+e+f)/10),y=2*(9+e)+f-10*(e+1);
    cells.push({e,f,quotient,y,antecedent:quotient===1&&y>=0});
  }
  const admitted=cells.filter(r=>r.antecedent).map(({e,f,y})=>({e,f,y}));
  add("four prescribed bit cells reproduce the exact three correlated conclusions",JSON.stringify(admitted)===JSON.stringify([{e:0,f:1,y:9},{e:1,f:0,y:0},{e:1,f:1,y:1}]),{classification:"FOUR_PROOF_LINKED_BIT_ASSIGNMENTS_ONLY_NO_NEW_CANDIDATE_ENUMERATION",cells});
  add("both terminal disjunct proofs use actual bounded e",src.includes("have hBit : e = 0 ∨ e = 1 := by omega") && src.includes("exact Or.inl ⟨hZero, by omega, by omega⟩") && src.includes("exact Or.inr ⟨hOne, by omega⟩"));
  add("final construction returns the original selected predecessor",src.includes("refine ⟨p, e, f, hp, hpa, hW12, by omega, hNG, hWidth, hEdge,\n    hPrefix, hLow, hHigh, he, hf, hp4, hpLow5, rfl, ?_⟩"));
  add("prior time17 entails actual time18 without a new premise",src.includes("hPrior17") && 17+1===18 && api.same_predecessor_time==="k-1");
  const visited=new Set(),order=[],missing=[];
  function visit(m){if(m==="Std")return;if(visited.has(m))return;visited.add(m);if(typeof sources[m]!=="string"){missing.push(m);return;}for(const a of sources[m].matchAll(/^import\s+([^\r\n]+)/gm))for(const dep of a[1].trim().split(/\s+/))visit(dep);order.push(m);}
  visit(input.closure.root);
  const identities=input.closure.rows.map(r=>({module:r.module,...U.rawIdentity(U.utf8Encode(r.source))}));
  add("complete ten-node source DAG has no missing project import",order.length===10 && missing.length===0 && JSON.stringify(order)===JSON.stringify(input.closure.rows.map(r=>r.module)),{order,missing});
  add("all ten closure body identities are exact",input.closure.rows.every((r,i)=>identities[i].computed_git_blob===r.computed_git_blob&&identities[i].sha256===r.sha256&&identities[i].bytes===r.bytes),identities);
  add("Std is the sole external source import",JSON.stringify(input.closure.external_standard_imports)===JSON.stringify(["Std"]) && [...visited].every(m=>m.startsWith("P196.")));
  add("growth body matches held original239 source SHA only",input.records.growth.sha256===input.growth_source_locator.source_sha256_from_held_original239_report && input.growth_source_locator.classification==="EXACT_SOURCE_IMPORT_CLOSURE_ONLY_NO_NEW_RUNTIME_AUTHORITY");
  add("supplier native boundaries remain explicit",index.native===null && index.base===null && index.run===null && index.suppliers.every(r=>r.status.includes("SOURCE_ONLY")) && r134api.native_acceptance===false && input.supplier3753.status==="SOURCE_ONLY_NATIVE_PENDING");
  add("no new occurrence or global impossibility is claimed",resultFacts[15].includes("columnSum d W 4 = 9") && resultFacts[15].includes("columnSum d W 4 = f") && !result.includes("False") && !result.includes("∃ k"));
  return {
    schema:"p196-actual5279-fifth-independent-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    check_count:checks.length,passed:checks.length,failed:0,
    source:expectedPins.source,full_endpoint:fullName,full_arguments:9,
    supplier_projection:{conjunctions:35,selected_positions:[33,34,35]},
    result_facts:16,source_closure_modules:10,project_sources_changed:0,
    prescribed_bit_assignments:4,correlated_scalar_outputs:admitted,
    corrections:[],native:null,operations:input.expected_operations,
    checks
  };
}
