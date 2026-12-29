function AuthorConditionalThirdNineReview(input,U){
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

 function binderMap(header){
  const out={};let i=0;
  while(i<header.length){if(/\s/.test(header[i])){i++;continue;}if(header[i]!=="(")throw Error("Unexpected binder");const start=++i;let depth=1;while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;i++;}if(depth)throw Error("Unclosed binder");const inner=header.slice(start,i-1),colon=inner.indexOf(":"),type=inner.slice(colon+1).trim();for(const name of inner.slice(0,colon).trim().split(/\s+/))out[name]=type;}
  return out;
 }
 function splitAnd(s){
  let depth=0,start=0,parts=[];
  for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(s[i]==="∧"&&depth===0){parts.push(s.slice(start,i).trim());start=i+1;}}
  parts.push(s.slice(start).trim());return parts;
 }
 const body=role=>{const a=input.bodies.filter(x=>x.role===role);if(a.length!==1)throw Error("Missing role "+role);return a[0].body;},row=role=>input.bodies.find(x=>x.role===role);
 const name="actual196000_terminal100_head_ten_third_nine",source=body("source"),clean=stripComments(source);
 const t=theorem(source,name),a=audit(body("audit"),name),e=theorem(body("earlier_provider"),"actual196000_ten_nine_with_predecessors_nine_or_seventeen"),ea=audit(body("earlier_provider_audit"),"actual196000_ten_nine_with_predecessors_nine_or_seventeen"),r=theorem(body("terminal_provider"),"actual196_terminal100_nine_third_exclusions"),ra=audit(body("terminal_provider_audit"),"actual196_terminal100_nine_third_exclusions");
 const outer=outerConjunction(t.result),inner=outerConjunction(outer[1]),checks=[],add=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",details});
 const pins=input.bodies.map(x=>{const p=U.rawIdentity(U.utf8Encode(x.body));return{role:x.role,git:p.computed_git_blob,ok:p.computed_git_blob===x.record.git_blob&&p.bytes===x.record.bytes&&p.sha256===x.record.sha256};});
 add("whole_input_identities",input.bodies.length===7&&pins.every(x=>x.ok),pins);
 const expected=["T","L","W","Z","p","g","d","hT","hp","hg","hd","hL","hu0","hcU","hcV","hcR","hG","hG1","hcG","hlater","hD2"];
 add("full21_explicit_input_order_and_audit",JSON.stringify(t.names)===JSON.stringify(expected)&&norm(t.header)===norm(a.header)&&norm(t.result)===norm(a.result),{inputs:t.names,complete_audit:true});
 add("literal_entire_earlier_full15_conclusion",norm(outer[0])===norm(e.result)&&norm(e.result)===norm(ea.result),{includes:"Whole previous combined state, all predecessor witnesses/maps/ports, L≥5, U3≥9, and G2=9∨17."});
 add("literal_entire_terminal_full12_conclusion",norm(inner[0])===norm(r.result)&&norm(r.result)===norm(ra.result),{includes:"W≥3, Z=W+1, full active G-to-D iterPairs3 map, all four third-column exclusions."});
 add("exact_same_supplied_G2_equality",norm(inner[1])===norm("columnSum g W 2 = 9"),{result:"columnSum g W2=9",new_witness:false,global_quantification:false});
 const bm=binderMap(t.header),be=binderMap(e.header),br=binderMap(r.header),union={...br,...be};
 const unionRows=Object.keys(union).map(n=>({name:n,expected:norm(union[n]),actual:norm(bm[n]||""),ok:norm(union[n])===norm(bm[n]||"")}));
 add("exact_union_of_provider_premises",Object.keys(bm).length===21&&Object.keys(union).length===21&&unionRows.every(x=>x.ok),{shared_hT:"Use existing stronger8≤T; derive terminal3≤T privately.",fields:unionRows});
 const eCall="actual196000_ten_nine_with_predecessors_nine_or_seventeen T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1",rCall="actual196_terminal100_nine_third_exclusions T W Z g d (three_from_eight T hT) hg hd hcG hlater hG1 hD2";
 add("two_exact_provider_applications",e.names.length===15&&r.names.length===12&&norm(t.proof).includes(norm(eCall))&&norm(t.proof).includes(norm(rCall)),{earlier:eCall,terminal:rCall,same_T_and_g:true});
 const extra=outerConjunction(e.result)[1],extraParts=splitAnd(extra),terminalParts=splitAnd(r.result);
 const range=extraParts[2]?.trim();const rangeInner=range?.startsWith("(")?balancedAt(range,0).inner:range;
 add("projection_targets_and_disjunction_elimination",extraParts.length===3&&norm(rangeInner||"")===norm("columnSum g W 2 = 9 ∨ columnSum g W 2 = 17")&&terminalParts.length===7&&norm(terminalParts[6])===norm("columnSum g W 2 ≠ 17")&&norm(t.proof).includes(norm("rcases hEarlier.2.2.2 with hNine | hSeventeen"))&&norm(t.proof).includes(norm("False.elim (hTerminal.2.2.2.2.2.2 hSeventeen)")),{earlier_projection:"hEarlier.2.2.2",terminal_projection:"hTerminal"+".2".repeat(6),terminal_components:terminalParts.length});
 add("literal_later_nongrowth_field_preserved",norm(bm.hlater)===norm(br.hlater)&&norm(bm.hcG)===norm(br.hcG)&&norm(bm.hD2)===norm(br.hD2)&&norm(t.proof).includes(norm("hg hd hcG hlater hG1 hD2")),{hlater_domain:"T-3<s≤T, every canonical f,K",terminal_input_row:"same d at actual time T",no_weakened_interval:true});
 const rr=JSON.parse(body("terminal_original_result"));
 add("existing_terminal_receipt_matches_exact_pair",rr.source_sha256===row("terminal_provider").record.sha256&&rr.audit_sha256===row("terminal_provider_audit").record.sha256&&rr.explicit_inputs===12&&rr.status==="COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_FULL_IMPORTED_CONTRACT_AUDIT_PASS",{source_sha256:rr.source_sha256,audit_sha256:rr.audit_sha256,child_provider_native_calls:0,qualification:"Historical accepted result reused; no new child execution."});
 const priv=[...clean.matchAll(/\bprivate theorem\s+(\w+)/g)].map(x=>x[1]),bad=/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|run_tac)\b/;
 add("only_small_age_helper_public_solver_zero",priv.length===1&&priv[0]==="three_from_eight"&&norm(clean).includes(norm("(T : Nat) (hT : 8 ≤ T) : 3 ≤ T := by omega"))&&!/\bomega\b/.test(t.proof)&&!bad.test(clean)&&!bad.test(stripComments(body("audit"))),{private_helpers:priv,max_helper_Nat_variables:1,public_omega_calls:0});
 add("complete_final_constructor_and_audit_application",norm(t.proof).includes(norm("exact ⟨hEarlier, hTerminal, hNine⟩"))&&norm(a.application)===norm(name+" T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2")&&[...clean.matchAll(/^theorem\s+/gm)].length===1&&!/^\s*(?:variable|parameter|constant|opaque)\b/m.test(clean),{retained_providers:2,public_endpoints:1,native_invocations:0});
 return{schema:"p196-conditional000-terminal100-third-nine-author-comparison-v1",author:"/root/native_route",scope:"AUTHOR_SOURCE_COMPARISON_ONLY_NOT_LEAN",execution_number:1,checks,pass_count:checks.filter(x=>x.status==="PASS").length,fail_count:checks.filter(x=>x.status==="FAIL").length,native_invocations:0,provider_replays:0};

}
