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
const s=stripComments(input.source.body),a=stripComments(input.audit.body),expected=[["one_six_fifteen_fourth_le_nine",7],["no_output_one_six_fifteen_seventeen",8]],ex=[...a.matchAll(/\bexample\b/g)];
function decl(n){const p=theorem(input.source.body,n),at=s.indexOf(" := by",s.indexOf("theorem "+n))+6,t=s.slice(at),m=/\n(?:private theorem|theorem|#print|end)\b/.exec(t);p.proof=m?t.slice(0,m.index):t;return p;}
ck("two_full_imported_contracts",ex.length===2&&expected.every(([n,k],j)=>{const start=ex[j].index+7,c=colonAt(a,start),e=a.indexOf(" :=\n  "+n,c),p=decl(n);return e>=0&&norm(a.slice(start,c))===norm(p.header)&&norm(a.slice(c+1,e))===norm(p.result)&&p.names.length===k&&a.slice(e+4).split("\n")[0].trim()===n+" "+p.names.join(" ");}),expected);
ck("accepted_prefix_only_import",s.match(/^import\s+\S+/gm)?.join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"&&input.prefix.git_blob==="bddb63494cb05566e4013ecc37bb0ad00c35c7d6");
ck("source_safety_public_solver_zero",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(s))&&expected.every(([n])=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(n).proof))));
ck("all_axiom_requests",expected.every(([n])=>s.includes("#print axioms "+n)&&a.includes("#print axioms "+n)));
const apis=[["prefix","no_overflow_outer_ge_two",4],["prefix","overflow_one_six_forces_large_delay",7],["foundation","folded_emission_overflow",5],["foundation","folded_delay_update",5],["foundation","folded_carry_transition",5],["foundation","output_bounded",2],["foundation","carry_bounded",3]];
ck("exact_provider_api_arities",apis.every(([key,n,k])=>theorem(input[key].body,n).names.length===k),apis);
let good=true;for(let b=0;b<=1;b++){if(6<=(5+b)%10)good&&=b===1;good&&=!(6<=(14+b)%10);if(Math.floor((9+b)/10)===1)good&&=b===1;}for(let q=0;q<=18;q++)if(15===q%10+6)good&&=q===9;
ck("small_scalar_models",good);
ck("existing_one_six_classification_reused",decl("one_six_fifteen_fourth_le_nine").proof.includes("overflow_one_six_forces_large_delay q L ha")&&decl("one_six_fifteen_fourth_le_nine").proof.includes("rcases hBase.2.1 with hFive | hFourteen"));
ck("same_row_exact_delay_and_binary_ports",s.includes("hDelay2 ▸ hAtLeast6")&&s.includes("hSecond : q 1 = 5 ∧ carry q (L - 2) = 1")&&s.includes("hThird : q 2 = 9")&&s.includes("hBack3 : carry q (L - 3) = 1")&&s.includes("hDelayZero : extended q L (L - 3) = 0"));
ck("active_width_and_final_ordinary_digit_bound",norm(decl("one_six_fifteen_fourth_le_nine").header).includes("(hL:4≤L)")&&s.includes("hActive3 : 3 < L")&&s.includes("nextColumns q L 3 = output q 3")&&s.includes("_ ≤ 9 := output_bounded q 3"));
ck("seventeen_specialization",decl("no_output_one_six_fifteen_seventeen").proof.includes("one_six_fifteen_fourth_le_nine q L ha hL h0 h1 h2")&&decl("no_output_one_six_fifteen_seventeen").proof.includes("hFalse (h3 ▸ hBound)"));
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
