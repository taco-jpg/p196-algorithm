function AuthorFourthLowerBoundReview(input,U) {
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

  const body=role=>{const a=input.bodies.filter(x=>x.role===role);if(a.length!==1)throw Error("Missing/duplicate role "+role);return a[0].body;};
  const source=body("source"),auditSource=body("audit"),clean=stripComments(source);
  const name="physical000_ten_nine_third_nine_or_seventeen";
  const t=theorem(source,name),a=audit(auditSource,name),old=theorem(body("physical_provider"),"physical000_ten_nine_third_profiles");
  const pair=outerConjunction(t.result),checks=[];
  const add=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",details});
  const identities=input.bodies.map(x=>{const p=U.rawIdentity(U.utf8Encode(x.body));return{role:x.role,git:p.computed_git_blob,ok:p.computed_git_blob===(x.record.git_blob||x.record.sha)&&p.bytes===x.record.bytes&&p.sha256===x.record.sha256};});
  add("whole_source_and_provider_identity",input.bodies.length===7&&identities.every(x=>x.ok),identities);
  const expected=["u","L","hu","hL","hu0","hcU","hcV","hcR","hG","hG1","hu2","hu3"];
  add("full12_public_contract_and_audit",JSON.stringify(t.names)===JSON.stringify(expected)&&norm(t.header)===norm(a.header)&&norm(t.result)===norm(a.result),{explicit_inputs:t.names,entire_audit_result:true});
  add("whole_old_physical_result_preserved",norm(pair[0])===norm(old.result),{comparison:"Literal entire old full10 result retained as first conjunct, whitespace only."});
  const expectedHeader=old.header.replace("(hL : 3 ≤ L)","(hL : 4 ≤ L)")+" (hu2 : u 2 = 4) (hu3 : 9 ≤ u 3)";
  add("premise_delta_exact",norm(t.header)===norm(expectedHeader),{changed:"L≥3 to L≥4",added:["U2=4","U3≥9"],other_premises_unchanged:true});
  add("new_endpoint_exact",norm(pair[1])===norm("nextColumns (nextColumns (nextColumns u L) L) L 2 = 9 ∨ nextColumns (nextColumns (nextColumns u L) L) L 2 = 17"),{terminal100_import:false,actual_orbit_premise:false});
  const profileCalls=[
"physical000_ten_nine_third_profiles u L hu (three_le L hL) hu0 hcU hcV hcR hG hG1",
"four_output_profile (u 2) (v 2) (r 2) (g 2) (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) hP hu2",
"physical000_ten_nine_profile u L hu (two_le L hL) hu0 hcU hcV hcR hG hG1",
"obtain ⟨hV2, hBackU3, _, hOutput⟩ := hEight",
"exact hNine.2.2.2.2.2"];
  add("existing_correlated_profile_reused",profileCalls.every(s=>norm(t.proof).includes(norm(s))),{calls:profileCalls,branches:"V2=8 x0 examined physically; V2=9 x1 supplies G2=9 directly."});
  const indexCalls=["folded_carry_transition u L 3 h3 hu.2.2.2.1","folded_carry_transition v L 3 h3 hv.2.2.2.1","folded_carry_transition r L 3 h3 hr.2.2.2.1","next_column_no_overflow u L 3 h3 hu.2.2.2.1 hcU","next_column_no_overflow v L 3 h3 hv.2.2.2.1 hcV"];
  add("fourth_column_indices_and_nonoverflow_equations",indexCalls.every(s=>norm(t.proof).includes(norm(s)))&&norm(clean).includes(norm("L - 1 - 3 = L - 4"))&&norm(t.proof).includes(norm("have h3 : 3 < L := three_lt L hL")),{calls:indexCalls,reflected_next_index:"L-4",active_index:"3<L"});
  const balances=[
"0 = (u 3 + carry u (L - 4)) / 10",
"v 3 = 18",
"carry v (L - 3) = 1",
"r 3 + 20 = 36 + carry v (L - 4)",
"r 3 = 16 + carry v (L - 4)",
"carry r (L - 3) = 1",
"simpa only [hBackV3, hBackR3, Nat.reduceMul, Nat.reduceAdd] using hOutput"];
  add("same_physical_fourth_balance_chain",balances.every(s=>norm(t.proof).includes(norm(s))),{balances,final_scalar_output:"14+2*1+1=17"});
  const carryFacts=["carry u 3 = 0","carry u 4 = 0","carry v 3 = 0","carry v 4 = 1","obtain ⟨_, _, _, _, _, _, hLowU2, hLowV2, _⟩ := hPorts"];
  add("ordinary_carries_retained",carryFacts.every(s=>norm(t.proof).includes(norm(s))),{facts:carryFacts,critical_terms:"Emission3 includes ordinary next carry U4/V4 plus reflected current carry; V4=1 retained."});
  const apis=[
["physical000_ten_nine_third_profiles","physical_provider",10,1],
["four_output_profile","scalar_provider",9,1],
["physical000_ten_nine_profile","ports_provider",10,1],
["admissible_next","foundation_provider",3,2],
["folded_carry_transition","foundation_provider",5,3],
["next_column_no_overflow","foundation_provider",6,2],
["carry_bounded","foundation_provider",5,2]];
  const apiRows=apis.map(([name,role,arity,count])=>({name,arity:theorem(body(role),name).names.length,expected_arity:arity,calls:(t.proof.match(new RegExp("\\b"+name+"\\b","g"))||[]).length,expected_calls:count}));
  add("provider_api_shapes",apiRows.every(x=>x.arity===x.expected_arity&&x.calls===x.expected_calls),apiRows);
  const priv=[...clean.matchAll(/\bprivate theorem\s+(\w+)/g)].map(m=>m[1]),natCounts=priv.map(name=>{const h=theorem(source,name).header;return{name,count:[...h.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0)};});
  const forbidden=/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|run_tac)\b/;
  add("small_private_helpers_public_solver_zero",priv.length===8&&natCounts.every(x=>x.count<=3)&&!/\bomega\b/.test(t.proof)&&!forbidden.test(clean)&&!forbidden.test(stripComments(auditSource)),{private_helpers:natCounts,public_omega_calls:0,native_invocations:0});
  add("audit_application_and_module_scope",norm(a.application)===norm(name+" u L hu hL hu0 hcU hcV hcR hG hG1 hu2 hu3")&&[...clean.matchAll(/^theorem\s+/gm)].length===1&&!/^\s*(?:variable|parameter|constant|opaque)\b/m.test(clean)&&!/\bTerminal/.test(clean),{full_audit_application:name+" u L hu hL hu0 hcU hcV hcR hG hG1 hu2 hu3",public_endpoint_count:1,canonical_or_terminal_step_claim:false});
  return{schema:"p196-physical000-fourth-lower-bound-author-comparison-v1",author:"/root/native_route",scope:"AUTHOR_SOURCE_COMPARISON_ONLY_NOT_LEAN",execution_number:1,checks,pass_count:checks.filter(x=>x.status==="PASS").length,fail_count:checks.filter(x=>x.status==="FAIL").length,native_invocations:0,provider_replays:0};

}
