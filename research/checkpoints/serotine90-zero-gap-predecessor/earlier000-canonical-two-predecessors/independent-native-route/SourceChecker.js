function IndependentCanonicalTwoParentReview(input, U) {
  function stripComments(s) {
    let out="", i=0, block=0, line=false;
    while (i<s.length) {
      if (line) { if(s[i]==="\n"){line=false;out+="\n";} else out+=" "; i++; continue; }
      if (block) { if(s.slice(i,i+2)==="/-"){block++;out+="  ";i+=2;} else if(s.slice(i,i+2)==="-/"){block--;out+="  ";i+=2;} else {out+=s[i]==="\n"?"\n":" ";i++;} continue; }
      if(s.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
      if(s.slice(i,i+2)==="--"){line=true;out+="  ";i+=2;continue;}
      out+=s[i++];
    }
    if(block)throw Error("Unclosed block comment");
    return out;
  }
  const norm=s=>s.replace(/\s+/g,"");
  function colonAt(s,start) {
    const pairs={"(":")","[":"]","{":"}"}, stack=[];
    for(let i=start;i<s.length;i++){
      const c=s[i];if(pairs[c])stack.push(pairs[c]);else if([")","]","}"].includes(c)){if(stack.pop()!==c)throw Error("Unbalanced binders");}
      else if(c===":"&&stack.length===0)return i;
    } throw Error("Missing top-level result colon");
  }
  function names(header){
    const groups=[];let i=0;
    while(i<header.length){
      if(/\s/.test(header[i])){i++;continue;}
      if(header[i]!=="(")throw Error("Unexpected explicit header token");
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;i++;}
      if(depth)throw Error("Unclosed binder");
      const inner=header.slice(start,i-1), colon=inner.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      groups.push(...inner.slice(0,colon).trim().split(/\s+/));
    } return groups;
  }
  function theorem(body,name){
    const s=stripComments(body), re=new RegExp("\\btheorem\\s+"+name+"\\b","g"), ms=[...s.matchAll(re)];
    if(ms.length!==1)throw Error("Expected unique theorem "+name);
    const start=ms[0].index+ms[0][0].length, colon=colonAt(s,start), end=s.indexOf(" := by",colon);
    if(end<0)throw Error("Missing theorem proof delimiter "+name);
    const print=s.indexOf("\n#print axioms",end);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),proof:s.slice(end+6,print<0?s.length:print),names:names(s.slice(start,colon))};
  }
  function audit(body,name){
    const s=stripComments(body), m=/\bexample\b/.exec(s);if(!m)throw Error("Missing audit example");
    const start=m.index+m[0].length,colon=colonAt(s,start),marker=" :=\n  "+name,end=s.indexOf(marker,colon);
    if(end<0)throw Error("Missing terminal audit application "+name);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),application:s.slice(end+4,s.indexOf("\n#print",end)).trim(),names:names(s.slice(start,colon))};
  }
  function balancedAt(s,start){
    if(s[start]!=="(")throw Error("Expected parenthesized result");
    let depth=0;
    for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0)return {inner:s.slice(start+1,i),end:i+1};}
    throw Error("Unbalanced result");
  }
  function outerConjunction(s){
    const a=balancedAt(s,0),tail=s.slice(a.end).trim();if(!tail.startsWith("∧"))throw Error("Missing outer conjunction");
    const btxt=tail.slice(1).trim(),b=balancedAt(btxt,0);if(b.end!==btxt.length)throw Error("Trailing result after outer conjunction");
    return [a.inner,b.inner];
  }
  const body=role=>{const xs=input.bodies.filter(x=>x.role===role);if(xs.length!==1)throw Error("Missing/duplicate role "+role);return xs[0].body;};
  const c=theorem(body("core_source"),"actual196_one_six_four_two_predecessors");
  const ca=audit(body("core_audit"),"actual196_one_six_four_two_predecessors");
  const w=theorem(body("wrapper_source"),"actual196000_ten_nine_with_predecessors");
  const wa=audit(body("wrapper_audit"),"actual196000_ten_nine_with_predecessors");
  const old=theorem(body("old_canonical_provider"),"actual196000_ten_nine_third_profiles");
  const p164=theorem(body("incoming164_provider"),"one_six_four_predecessor");
  const p10149=theorem(body("incoming10149_provider"),"ten_fourteen_nine_predecessor");
  const split=outerConjunction(w.result), allSelected=["core_source","core_audit","wrapper_source","wrapper_audit"].map(body).map(stripComments);
  const checks=[];
  function add(id,ok,details){checks.push({id,status:ok?"PASS":"FAIL",details});}
  const identities=input.bodies.map(x=>{const p=U.rawIdentity(U.utf8Encode(x.body));return {role:x.role,git:p.computed_git_blob,ok:p.computed_git_blob===x.record.sha&&p.sha256===x.record.sha256&&p.bytes===x.record.bytes};});
  add("whole_input_identities",input.bodies.length===10&&identities.every(x=>x.ok),identities);
  const expectedC=["t","L","p","ht","hp","hL","h0","h1","h2"],expectedW=["T","L","W","p","g","hT","hp","hg","hL","hu0","hcU","hcV","hcR","hG","hG1"];
  add("explicit_input_contracts",JSON.stringify(c.names)===JSON.stringify(expectedC)&&JSON.stringify(w.names)===JSON.stringify(expectedW)&&norm(c.header)===norm(ca.header)&&norm(w.header)===norm(wa.header),{core:c.names,wrapper:w.names});
  add("complete_imported_audits",norm(c.result)===norm(ca.result)&&norm(w.result)===norm(wa.result)&&norm(ca.application)==="actual196_one_six_four_two_predecessorstLpht hphLh0h1h2".replace(/\s/g,"")&&norm(wa.application)==="actual196000_ten_nine_with_predecessorsTLWpghThphghLhu0hcUhcVhcRhGhG1",{core_full_result:true,wrapper_full_result:true,terminal_marker:"Explicit final application; inner let := clauses retained."});
  add("literal_entire_old_result_retained",norm(split[0])===norm(old.result)&&norm(w.header)===norm(old.header.replace("(hT : 7 ≤ T)","(hT : 8 ≤ T)")),{comparison:"Entire first outer conjunct, whitespace only; header differs only in hT7 to8."});
  const expectedSecond=c.result.replaceAll("(t - 1)","(T - 7)").replaceAll("(t - 2)","(T - 8)");
  add("same_two_actual_ages_and_full_added_result",norm(split[1])===norm(expectedSecond)&&c.result.includes("Canonical (orbit 196 (t - 1)) d K")&&c.result.includes("Canonical (orbit 196 (t - 2)) e J"),{only_result_relabeling:["t-1 to T-7","t-2 to T-8"],same_supplied_p:true});
  const qStart=c.result.indexOf("(carry q K = 1"),sStart=c.result.indexOf("(carry s J = 0");
  const qBlock=balancedAt(c.result,qStart).inner,sBlock=balancedAt(c.result,sStart).inner;
  const qExpected=p164.result.replace(/\bL\b/g,"K"),sExpected=p10149.result.replace(/\bq\b/g,"s").replace(/\bL\b/g,"J");
  add("all_physical_ports_retained",norm(qBlock)===norm(qExpected)&&norm(sBlock)===norm(sExpected),{q_terms:11,s_terms:11,source_arities:[p164.names.length,p10149.names.length],premises_not_extended:true});
  const requiredMaps=[
"L = K + 1 ∧ K = J",
"∀ i, i < L → nextColumns q K i = columnSum p L i",
"∀ i, i < K → nextColumns s J i = q i",
"(iterPairs s J 2).1 = L",
"∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i"];
  add("complete_active_maps_and_widths",requiredMaps.every(x=>norm(c.result).includes(norm(x)))&&!/\b(?:q|s)\s*=\s*(?:q|s)\b/.test(c.result),{clauses:requiredMaps,tail_equality_claim:false});
  const api=[
["numeric196_width_bounds","foundation_provider",1,2],
["canonical_admissible","foundation_provider",4,2],
["representation_next","foundation_provider",6,2],
["represented_prefix_iff","prefix_provider",12,2],
["canonical_columns_agree","prefix_provider",7,3],
["iterPairs_representation","foundation_provider",7,1],
["one_six_four_predecessor","incoming164_provider",7,1],
["ten_fourteen_nine_predecessor","incoming10149_provider",7,1]];
  const apiRows=api.map(([name,role,arity,count])=>({name,arity:theorem(body(role),name).names.length,calls:(c.proof.match(new RegExp("\\b"+name+"\\b","g"))||[]).length,expected_arity:arity,expected_calls:count}));
  add("provider_api_arity_and_call_custody",apiRows.every(x=>x.arity===x.expected_arity&&x.calls===x.expected_calls),apiRows);
  const clocks=[
"DecimalWidthGrowth.numeric196_width_bounds (t - 1)","DecimalWidthGrowth.numeric196_width_bounds (t - 2)",
"parent_width (t - 1) K hLowerK","parent_width (t - 2) J hLowerJ",
"change orbit 196 (t - 1 + 1) = orbit 196 t",
"change orbit 196 (t - 2 + 1) = orbit 196 (t - 1)",
"rw [← LychrelCertificates.orbit_add, previous_two_clock t ht]"];
  add("numeric_width_and_clock_bridge",clocks.every(x=>norm(c.proof).includes(norm(x)))&&norm(body("core_source")).includes(norm("(h : t + 11 ≤ 4 * K) : 3 ≤ K := by omega")),{calls:clocks,minimum_integer_width:"t+11≤4K with t≥0 implies K≥3; no new width premise"});
  const orientations=[
"(hfm i hiNext).symm.trans (hSameQ i hiNext)",
"(hfPrevM i hiNext).symm.trans (hSameS i hiNext)",
"(hfTwoM i hiNext).symm.trans (hSameTwo i hiNext)",
"hWidthQ.symm.trans hPhysicalQ.2.1",
"hWidthS.symm.trans hPhysicalS.2.1",
"⟨hK, hPhysicalQ.2.2.1, hPhysicalQ.2.2.2.1, hPhysicalQ.2.2.2.2.1⟩"];
  add("transport_orientation_and_same_intermediate_row",orientations.every(x=>norm(c.proof).includes(norm(x))),{inspected_transports:orientations});
  const wrap=[
"actual196000_ten_nine_third_profiles T L W p g (seven_from_eight T hT) hp hg hL hu0 hcU hcV hcR hG hG1",
"actual196_one_six_four_two_predecessors (T - 6) L p (earlier_two T hT) hp hL hu0 hOld.2.2.2.1 hOld.2.2.2.2.1",
"rw [previous_one T, previous_two T] at hIncoming","exact ⟨hOld, hIncoming⟩"];
  add("wrapper_uses_old_forced_prefix_without_extra_premises",wrap.every(x=>norm(w.proof).includes(norm(x)))&&!/\bomega\b/.test(w.proof)&&!/\bomega\b/.test(c.proof),{old_forced_prefix_projections:["hOld.2.2.2.1 = u1=6","hOld.2.2.2.2.1 = u2=4"],calls:wrap});
  const prohibited=/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|run_tac)\b/;
  add("source_safety_scope_and_public_solver_boundary",allSelected.every(x=>!prohibited.test(x))&&allSelected.every(x=>!/^\s*(?:variable|parameter|constant|opaque)\b/m.test(x))&&allSelected.every(x=>x.includes("set_option autoImplicit false")),{native_invocations:0,source_edits:0,audit_edits:0,public_omega_calls:0,custom_axiom_or_placeholder:false});
  return {schema:"p196-independent-canonical-two-parent-comparison-v1",reviewer:"/root/native_route",execution_number:1,scope:"SOURCE_COMPARISON_ONLY_NOT_LEAN",checks,pass_count:checks.filter(x=>x.status==="PASS").length,fail_count:checks.filter(x=>x.status==="FAIL").length,native_invocations:0,provider_replays:0};
}
