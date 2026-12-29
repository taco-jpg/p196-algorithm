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
const s=stripComments(input.source.body),a=stripComments(input.audit.body);
function decl(n){const p=theorem(input.source.body,n),at=s.indexOf(" := by",s.indexOf("theorem "+n))+6,t=s.slice(at),m=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(t);p.proof=m?t.slice(0,m.index):t;return p;}
const expected=[["four_prefix_width_ge_seven",4],["three_step_four_prefix_last_carry_one",4],["numeric_three_step_four_prefix_incoming_grows",9],["actual196_five_seven_four_eleven_incoming_grows",9]],ex=[...a.matchAll(/\bexample\b/g)];
ck("four_full_imported_contracts",ex.length===4&&expected.every(([n,k],j)=>{const start=ex[j].index+7,c=colonAt(a,start),e=a.indexOf(" :=\n  "+n,c),p=decl(n);return e>=0&&norm(a.slice(start,c))===norm(p.header)&&norm(a.slice(c+1,e))===norm(p.result)&&p.names.length===k&&a.slice(e+4).split("\n")[0].trim()===n+" "+p.names.join(" ");}),expected);
ck("single_exact_supplier_import",s.match(/^import\s+\S+/gm)?.join("\n")==="import P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction"&&input.supplier.git_blob==="bcea4ecdc537e931801428553e755b49078d3a41");
ck("safety_and_public_solver_zero",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(s))&&expected.every(([n])=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(n).proof))));
ck("all_axiom_requests",expected.every(([n])=>s.includes("#print axioms "+n)&&a.includes("#print axioms "+n)));
const raw=decl("three_step_four_prefix_last_carry_one"),num=decl("numeric_three_step_four_prefix_incoming_grows"),actual=decl("actual196_five_seven_four_eleven_incoming_grows");
ck("only_the_active_four_prefix_is_assumed",s.includes("4 ≤ L ∧ q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 4 ∧ q 3 = 11")&&!/\bSixPrefix\b/.test(s)&&actual.names.join()==="T,W,Z,p,d,hT,hp,hd,hPrefix");
const small=[4,5,6].map(w=>({width:w,mirror:w-1-3,value:[5,7,4][w-1-3]}));
ck("all_small_target_widths_and_three_back_bounds",small.every(x=>x.mirror<3&&x.value!==11)&&raw.proof.includes("width_before_seven")&&raw.proof.includes("width_before_six")&&raw.proof.includes("width_before_five"),small);
ck("existing_nongrowing_three_step_obstruction_reused",raw.proof.includes("no_three_step_nongrowing_four_prefix q L ha hWidth0 hc")&&norm(raw.result)==="carry(iterPairsqL2).2(iterPairsqL2).1=1"&&raw.proof.includes("hTwo.2.2.1"));
ck("numeric_two_and_three_rows_share_the_same_seed",num.proof.includes("iterPairs_representation n e q L 3 he (fun _ _ => rfl)")&&num.proof.includes("iterPairs_representation n e q L 2 he (fun _ _ => rfl)")&&num.header.includes("Canonical (orbit n 2) p W")&&num.header.includes("Canonical (orbit n 3) d Z"));
ck("entire_step_two_carry_and_step_three_prefix_transport",num.proof.includes("(hRep3 i hi').symm.trans (hCols3 i hi')")&&num.proof.includes("(hRep2 i hi).symm.trans (hCols2 i hi)")&&num.proof.includes("(iterPairs q L 2).2 (columnSum p W) (iterPairs q L 2).1 hWhole2")&&num.proof.includes("hCarryEq.symm.trans hRaw"));
let times=true;for(let t=3;t<=100;t++)times&&=t-3+2===t-1&&t-3+3===t&&t-1+1===t;
ck("actual_exact_predecessor_and_target_times",times&&actual.header.includes("Canonical (orbit 196 (T - 1)) p W")&&actual.header.includes("Canonical (orbit 196 T) d Z")&&actual.proof.includes("orbit_add 196 (T - 3) 2")&&actual.proof.includes("orbit_add 196 (T - 3) 3")&&actual.proof.includes("change orbit 196 (T - 1 + 1) = orbit 196 T"));
ck("full_actual_growth_width_and_active_map_contract",norm(actual.result)==="carry(columnSumpW)W=1∧6≤W∧Z=W+1∧(∀i,i<Z→nextColumns(columnSumpW)Wi=columnSumdZi)"&&actual.proof.includes("(orbit 196 (T - 1)) p (columnSum p W) W hp (fun _ _ => rfl)")&&actual.proof.includes("predecessor_width W Z hZ hMinZ")&&actual.proof.includes("(hRep i hi').symm.trans (hColumns i hi')"));
const apis=[["supplier","no_three_step_nongrowing_four_prefix",9],["foundation","admissible_next",3],["foundation","canonical_admissible",4],["foundation","canonical_exists",2],["foundation","iterPairs_representation",7],["foundation","representation_next",6],["foundation","carry_congr_upto",4],["foundation","orbit_add",3],["foundation","orbit_positive",3],["prefix","canonical_columns_agree",7]];
ck("exact_imported_supplier_api_arities",apis.every(([k,n,a])=>theorem(input[k].body,n).names.length===a),apis);
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
