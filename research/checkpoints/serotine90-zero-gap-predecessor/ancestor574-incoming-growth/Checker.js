function compare(input) {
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


const checks=[];function ck(name,pass,details){checks.push({name,pass:!!pass,details});}
const name="actual196000_terminal100_ancestor_incoming_growth",oldName="actual196000_terminal100_ancestor_fourth_profiles";
const s=stripComments(input.source.body),a=stripComments(input.audit.body),d=theorem(input.source.body,name),old=theorem(input.old.body,oldName),ex=[...a.matchAll(/\bexample\b/g)];
const proofs=d.proof.split(/\n#print/)[0],examples=ex.map(m=>{const start=m.index+7,c=colonAt(a,start),end=a.indexOf(" :=\n  "+name,c);if(end<0)throw Error("Missing exact audit application");return {header:a.slice(start,c).trim(),result:a.slice(c+1,end).trim(),application:a.slice(end+4).split("\n")[0].trim()};});
ck("two_complete_full21_imported_audits",examples.length===2&&examples.every(e=>norm(e.header)===norm(d.header)&&e.application===name+" "+d.names.join(" "))&&norm(examples[0].result)===norm(d.result)&&d.names.length===21);
ck("prior_full21_header_retained_literally",norm(d.header)===norm(old.header)&&d.names.join()===old.names.join());
const [kept,extra]=outerConjunction(d.result),[expandedKept,expandedExtra]=outerConjunction(examples[1].result);
ck("entire_prior_source_conclusion_retained_literally",norm(kept)===norm(old.result));
const oa=stripComments(input.oldAudit.body),oas=oa.indexOf("example")+7,oac=colonAt(oa,oas),oae=oa.indexOf(" := by",oac),oldExpanded=oa.slice(oac+1,oae).trim();
ck("entire_prior_expanded_audit_retained_literally",norm(expandedKept)===norm(oldExpanded));
const imports=s.match(/^import\s+\S+/gm)||[];
ck("three_exact_direct_suppliers",imports.join("\n")===[
"import P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth",
"import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth",
"import P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction"].join("\n")&&input.old.git_blob==="213cbd1374fa1d662455666fbae6c0f187271cfc"&&input.growth.git_blob==="f907933b11f0a6d1945e843cd8688fae1b53ca9a"&&input.tail.git_blob==="bcea4ecdc537e931801428553e755b49078d3a41");
ck("safety_and_public_solver_zero",!/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(s)&&!/\b(?:omega|simp_all|aesop|linarith)\b/.test(proofs));
ck("public_axiom_requests",s.includes("#print axioms "+name)&&a.includes("#print axioms "+name));
ck("same_existing_canonical_S_Q_U_witnesses",proofs.includes("obtain ⟨a, K, e, J, ha, he, hHistory, hProfile⟩ := hOld.2")&&proofs.includes("have hHistorySaved := hHistory")&&proofs.includes("⟨hOld, a, K, e, J, b, H, ha, he, hb, hHistorySaved, hProfile,")&&extra.includes("AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L")&&extra.includes("AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K"));
ck("exact_new_T_minus_nine_predecessor",extra.includes("Canonical (orbit 196 (T - 9)) b H")&&proofs.includes("canonical_exists (orbit 196 (T - 9))")&&proofs.includes("actual196_five_seven_four_incoming_grows (T - 8) H J b e hb' he hPrefix")&&s.includes("(T - 8) - 1 = T - 9"));
ck("no_new_age_premise_and_nontruncated_three_step_time",proofs.includes("have hT9 : 9 ≤ T := age_nine T hAge")&&proofs.includes("rw [three_steps_to_u T hT9] at hTime3")&&extra.includes("3 ≤ T - 8")&&d.names.join()==="T,L,W,Z,p,g,d,hT,hp,hg,hd,hL,hu0,hcU,hcV,hcR,hG,hG1,hcG,hlater,hD2");
ck("full_growing_ports_and_width_retained",proofs.includes("obtain ⟨hc, hH4, hWidth, hMap, hAge, hPorts⟩")&&proofs.includes("predecessor_width_six H J hWidth hProfile.1")&&extra.includes("6 ≤ H ∧ J = H + 1")&&extra.includes("FiveSevenFourGrowingIncoming (columnSum b H) H")&&proofs.includes("hAge, hH6, hWidth, hPorts, hMap, hWidth3, hWhole3, hTail"));
ck("entire_one_step_map_into_same_S",extra.includes("∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i")&&proofs.includes("(T - 8) H J b e hb' he hPrefix"));
ck("entire_three_step_map_into_same_U",extra.includes("(iterPairs (columnSum b H) H 3).1 = L")&&extra.includes("∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i")&&proofs.includes("(orbit 196 (T - 9)) b (columnSum b H) H 3 hb (fun _ _ => rfl)")&&proofs.includes("(orbit 196 (T - 6)) f p (iterPairs (columnSum b H) H 3).1 L hf hp")&&proofs.includes("(hRep3 i hi').symm.trans (hCols3 i hi')"));
ck("sixth_bound_is_conditional_and_reuses_existing_raw_supplier",extra.includes("columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5")&&proofs.includes("growing_five_seven_four_eleven_eighteen_sixth_ge_eight")&&proofs.includes("hH6 hc")&&proofs.includes("(hMap 4 (active_seven J 4 hProfile.1 (by decide))).trans hS4")&&proofs.includes("hMap 5 (active_seven J 5 hProfile.1 (Nat.le_refl 5))")&&proofs.includes("simpa only [hSixthMap] using hRaw"));
function defBody(body,n){const st=stripComments(body),at=st.indexOf("def "+n+" ");if(at<0)throw Error("Definition missing "+n);const eq=st.indexOf(":=",at),tail=st.slice(eq+2),end=/\n(?:def |private theorem |theorem |#print |end )/.exec(tail);if(!end)throw Error("Definition end missing "+n);return tail.slice(0,end.index).trim();}
const oneSix=defBody(input.physical.body,"OneSixFourContract"),tenFourteen=defBody(input.physical.body,"TenFourteenNineContract");
let history=defBody(input.physical.body,"AncestorHistory").replace("OneSixFourContract q K","("+oneSix+")").replace("TenFourteenNineContract s J","("+tenFourteen+")"),fourth=defBody(input.physical.body,"AncestorFourthResult");
const replacements={s:"(s 3)",q:"(q 3)",u:"(u 3)",x:"(carry s (J - 4))",y:"(carry q (K - 4))",t:"(s 4)",z:"(carry s (J - 5))"},scalar=defBody(input.scalar.body,"AncestorFourthProfiles").replace(/\b(?:s|q|u|x|y|t|z)\b/g,n=>replacements[n]);
const fs=fourth.indexOf("AncestorFourthProfiles"),fe=fourth.indexOf(" ∧",fs);if(fs<0||fe<0)throw Error("Physical profile application missing");fourth=fourth.slice(0,fs)+"("+scalar+")"+fourth.slice(fe);
const grow=defBody(input.growth.body,"FiveSevenFourGrowingIncoming");
let expanded=extra.replace("AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L","(let s := columnSum e J\n       let q := columnSum a K\n       let u := columnSum p L\n       "+history+")").replace("AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K","(let s := columnSum e J\n       let q := columnSum a K\n       let u := columnSum p L\n       "+fourth+")").replace("FiveSevenFourGrowingIncoming (columnSum b H) H","(let q := columnSum b H\n       let L := H\n       "+grow+")");
ck("entire_new_history_profiles_and_growth_ports_expanded_exactly",norm(expandedExtra)===norm(expanded)&&!/\b(?:AncestorHistory|AncestorFourthResult|AncestorFourthProfiles|FiveSevenFourGrowingIncoming|OneSixFourContract|TenFourteenNineContract)\b/.test(expandedExtra));
const apis=[["old",oldName,21],["growth","actual196_five_seven_four_incoming_grows",8],["tail","growing_five_seven_four_eleven_eighteen_sixth_ge_eight",10],["foundation","canonical_exists",2],["foundation","orbit_positive",3],["foundation","iterPairs_representation",7],["foundation","orbit_add",3],["foundation","canonical_admissible",4],["prefix","canonical_columns_agree",7]];
ck("exact_imported_api_arities",apis.every(([k,n,c])=>theorem(input[k].body,n).names.length===c),apis);
const privateNames=[...s.matchAll(/\bprivate theorem\s+(\w+)/g)].map(m=>m[1]),privateCounts=privateNames.map(n=>({name:n,nat_variables:[...theorem(input.source.body,n).header.matchAll(/\(([^()]*)\s*:\s*Nat\)/g)].reduce((v,m)=>v+m[1].trim().split(/\s+/).length,0)}));
ck("private_arithmetic_at_most_two_Nat_variables",privateCounts.every(x=>x.nat_variables<=2),privateCounts);
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
