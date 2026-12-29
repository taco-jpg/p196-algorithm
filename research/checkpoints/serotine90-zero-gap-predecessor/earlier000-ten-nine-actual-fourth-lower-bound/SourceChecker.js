function AuthorCanonicalFourthBoundReview(input,U){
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

 const body=role=>{const xs=input.bodies.filter(x=>x.role===role);if(xs.length!==1)throw Error("Missing/duplicate input role "+role);return xs[0].body;};
 const name="actual196000_ten_nine_with_predecessors_nine_or_seventeen",source=body("source"),clean=stripComments(source),auditSource=body("audit");
 const t=theorem(source,name),a=audit(auditSource,name),old=theorem(body("combined_provider"),"actual196000_ten_nine_with_predecessors"),oldAudit=audit(body("combined_provider_audit"),"actual196000_ten_nine_with_predecessors");
 const resultPair=outerConjunction(t.result),checks=[],add=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",details});
 const ids=input.bodies.map(x=>{const p=U.rawIdentity(U.utf8Encode(x.body));return{role:x.role,git:p.computed_git_blob,ok:p.computed_git_blob===x.record.git_blob&&p.bytes===x.record.bytes&&p.sha256===x.record.sha256};});
 add("whole_source_and_provider_identity",input.bodies.length===8&&ids.every(x=>x.ok),ids);
 const namesExpected=["T","L","W","p","g","hT","hp","hg","hL","hu0","hcU","hcV","hcR","hG","hG1"];
 add("same_full15_header_no_new_inputs",JSON.stringify(t.names)===JSON.stringify(namesExpected)&&norm(t.header)===norm(old.header)&&norm(t.header)===norm(a.header),{names:t.names,old_header_unchanged:true});
 add("entire_prior_combined_result_preserved",norm(resultPair[0])===norm(old.result)&&norm(old.result)===norm(oldAudit.result),{comparison:"Full prior combined theorem, including all old canonical fields and both complete predecessor witnesses/maps/ports, as literal first outer conjunct."});
 const added="5 ≤ L ∧ 9 ≤ columnSum p L 3 ∧ (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17)";
 add("exact_new_canonical_outputs",norm(resultPair[1])===norm(added),{same_supplied_p:true,same_supplied_g:true,added});
 const force=["have hU1 : u 1 = 6 := hOld.1.2.2.2.1","have hU2 : u 2 = 4 := hOld.1.2.2.2.2.1","have hWidth : W = L := hOld.1.1"];
 add("forced_prefix_and_width_from_same_prior_result",force.every(s=>norm(t.proof).includes(norm(s))),{projections:force});
 const fourth="actual196_one_six_four_fourth_lower_bound (T - 6) L p (earlier_two T hT) hp hL hu0 hU1 hU2";
 add("selected_fourth_provider_actual_clock",norm(t.proof).includes(norm(fourth))&&norm(clean).includes(norm("(hT : 8 ≤ T) : 2 ≤ T - 6 := by omega"))&&body("fourth_provider").includes("by_cases hFour : 4 ≤ L")&&input.selected_fourth_provider==="2a116bd2160518e8f584bdc4ad69204a6c7c3101",{call:fourth,selected_provider:input.selected_fourth_provider,superseded_provider_used:false});
 const map=["have hMap : ∀ i, i < W → rawG i = columnSum g W i","have h := hOld.1.2.1 i hi","simpa only [iterPairs, nextWidth, hcU, hcV, hcR, if_true] using h"];
 add("full_three_step_map_reused",map.every(s=>norm(t.proof).includes(norm(s))),{map,all_three_no_growth_flags_used:true,free_tail_equality:false});
 const transport=["(hMap 0 (zero_lt W hW)).trans hG","(hMap 1 (one_lt W hW)).trans hG1","(hMap 2 (two_lt W hW)).symm.trans hNine","(hMap 2 (two_lt W hW)).symm.trans hSeventeen"];
 add("same_G_head_inlets_and_third_output_transfer",transport.every(s=>norm(t.proof).includes(norm(s))),{transport,canonical_width_bound:"hW obtained from old W=L and hL≥3."});
 const physical="physical000_ten_nine_third_nine_or_seventeen u L hu hL4 hu0 hcU hcV hcR hRaw0 hRaw1 hU2 hFourth.2";
 add("all_physical12_premises_derived",norm(t.proof).includes(norm(physical))&&norm(t.proof).includes(norm("have hL4 : 4 ≤ L := four_from_five L hFourth.1"))&&norm(t.proof).includes(norm("have hRawRange : rawG 2 = 9 ∨ rawG 2 = 17 := hPhysical.2")),{call:physical,new_public_premises:0});
 const apis=[["actual196000_ten_nine_with_predecessors","combined_provider",15,1],["actual196_one_six_four_fourth_lower_bound","fourth_provider",9,1],["physical000_ten_nine_third_nine_or_seventeen","physical_provider",12,1],["canonical_admissible","foundation_provider",4,1]];
 const apiRows=apis.map(([name,role,n,c])=>({name,arity:theorem(body(role),name).names.length,expected_arity:n,calls:(t.proof.match(new RegExp("\\b"+name+"\\b","g"))||[]).length,expected_calls:c}));
 add("provider_api_shapes",apiRows.every(x=>x.arity===x.expected_arity&&x.calls===x.expected_calls),apiRows);
 const priv=[...clean.matchAll(/\bprivate theorem\s+(\w+)/g)].map(x=>x[1]),nat=priv.map(n=>({name:n,count:[...theorem(source,n).header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].reduce((k,m)=>k+m[1].trim().split(/\s+/).length,0)}));
 const bad=/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|run_tac)\b/;
 add("small_helpers_public_solver_zero",priv.length===5&&nat.every(x=>x.count<=1)&&!/\bomega\b/.test(t.proof)&&!bad.test(clean)&&!bad.test(stripComments(auditSource))&&!/^\s*(?:variable|parameter|constant|opaque)\b/m.test(clean),{helpers:nat,public_omega_calls:0,native_invocations:0});
 add("complete_imported_audit_and_no_terminal_extension",norm(a.result)===norm(t.result)&&norm(a.application)===norm(name+" T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1")&&!/^\s*import\s+.*Terminal/m.test(clean)&&[...clean.matchAll(/^theorem\s+/gm)].length===1,{complete_inner_lets_retained:true,full15_application:true,terminal_imports:0});
 return{schema:"p196-canonical000-fourth-bound-author-comparison-v1",author:"/root/native_route",scope:"AUTHOR_SOURCE_COMPARISON_ONLY_NOT_LEAN",execution_number:1,checks,pass_count:checks.filter(x=>x.status==="PASS").length,fail_count:checks.filter(x=>x.status==="FAIL").length,native_invocations:0,provider_replays:0};

}
