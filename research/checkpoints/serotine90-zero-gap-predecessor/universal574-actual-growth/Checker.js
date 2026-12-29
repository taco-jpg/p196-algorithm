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
const expected=[["three_step_five_seven_four_last_carry_one",4],["numeric_three_step_five_seven_four_incoming_grows",9],["actual196_five_seven_four_incoming_grows",8]],ex=[...a.matchAll(/\bexample\b/g)];
ck("three_full_imported_contracts",ex.length===3&&expected.every(([n,k],j)=>{const start=ex[j].index+7,c=colonAt(a,start),e=a.indexOf(" :=\n  "+n,c),p=decl(n);return e>=0&&norm(a.slice(start,c))===norm(p.header)&&norm(a.slice(c+1,e))===norm(p.result)&&p.names.length===k&&a.slice(e+4).split("\n")[0].trim()===n+" "+p.names.join(" ");}),expected);
ck("single_exact_raw_supplier_import",s.match(/^import\s+\S+/gm)?.join("\n")==="import P196.Direct196Nongrowth.Earlier000FiveSevenFourNongrowingObstruction"&&input.supplier.git_blob==="ee60bfbc80b91e215f2872d5e8640adad9a30bf4");
ck("safety_and_public_solver_zero",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(s))&&expected.every(([n])=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(n).proof))));
ck("all_axiom_requests",expected.every(([n])=>s.includes("#print axioms "+n)&&a.includes("#print axioms "+n)));
const raw=decl(expected[0][0]),num=decl(expected[1][0]),actual=decl(expected[2][0]);
ck("only_active_three_prefix_and_no_age_input",actual.names.join()==="T,W,Z,p,d,hp,hd,hPrefix"&&actual.header.includes("Prefix (columnSum d Z) Z 5 7 4")&&!/\b(?:FourPrefix|SixPrefix)\b/.test(s)&&!raw.header.includes("4 ≤ L"));
ck("arbitrary_initial_width_derived_inside_flat_case",raw.proof.includes("prefix_width_ge_five")&&raw.proof.includes("five_seven_four_predecessor")&&raw.proof.includes("input_width_ge_four")&&raw.proof.includes("two_thirteen_eleven_inverse")&&raw.proof.includes("width_before_five L (nextWidth q L) (next_width_le_succ q L) hWidth1")&&raw.proof.includes("simpa only [hFlatWidthB] using hWidth2"));
ck("existing_raw_false_endpoint_reused",raw.proof.includes("no_three_step_nongrowing_prefix q L ha hWidth0 hc")&&norm(raw.result)==="carry(iterPairsqL2).2(iterPairsqL2).1=1"&&raw.proof.includes("hTwo.2.2.1"));
const inverse=theorem(input.incoming.body,"five_seven_four_predecessor"),start=inverse.result.indexOf("(carry q L = 1"),grow=balancedAt(inverse.result,start).inner,defStart=s.indexOf("def FiveSevenFourGrowingIncoming"),defValue=s.indexOf(" :=\n",defStart)+4,defEnd=s.indexOf("\nprivate theorem",defValue);
ck("entire_correlated_growing_inverse_retained_literally",start>=0&&norm(s.slice(defValue,defEnd))===norm(grow),{supplier:input.incoming.git_blob,growing_result:grow});
ck("numeric_rows_share_one_positive_seed",num.proof.includes("iterPairs_representation n e q L 3 he (fun _ _ => rfl)")&&num.proof.includes("iterPairs_representation n e q L 2 he (fun _ _ => rfl)")&&num.header.includes("Canonical (orbit n 2) p W")&&num.header.includes("Canonical (orbit n 3) d Z"));
ck("entire_second_row_carry_and_third_row_prefix_transport",num.proof.includes("(hRep3 i hi').symm.trans (hCols3 i hi')")&&num.proof.includes("(hRep2 i hi).symm.trans (hCols2 i hi)")&&num.proof.includes("(iterPairs q L 2).2 (columnSum p W) (iterPairs q L 2).1 hWhole2")&&num.proof.includes("hCarryEq.symm.trans hRaw"));
ck("age_derived_from_existing_canonical_width_bound",actual.proof.includes("DecimalWidthGrowth.numeric196_width_bounds T")&&actual.proof.includes("(canonical_columns_agree (orbit 196 T) e d M Z he hd).1")&&actual.proof.includes("age_from_width T Z hMinZ hUpperZ")&&s.includes("(hZ : 5 ≤ Z) (hBound : 2 * Z ≤ T + 7)"));
ck("actual_exact_predecessor_and_target_times",actual.header.includes("Canonical (orbit 196 (T - 1)) p W")&&actual.header.includes("Canonical (orbit 196 T) d Z")&&actual.proof.includes("orbit_add 196 (T - 3) 2")&&actual.proof.includes("orbit_add 196 (T - 3) 3")&&actual.proof.includes("change orbit 196 (T - 1 + 1) = orbit 196 T"));
ck("full_actual_width_map_age_and_ports_contract",norm(actual.result)==="carry(columnSumpW)W=1∧4≤W∧Z=W+1∧(∀i,i<Z→nextColumns(columnSumpW)Wi=columnSumdZi)∧3≤T∧FiveSevenFourGrowingIncoming(columnSumpW)W"&&actual.proof.includes("(orbit 196 (T - 1)) p (columnSum p W) W hp (fun _ _ => rfl)")&&actual.proof.includes("(hRep i hi').symm.trans (hColumns i hi')"));
ck("same_predecessor_supplies_entire_physical_growth_ports",actual.proof.includes("have hPhysical := five_seven_four_predecessor\n    (columnSum p W) W")&&actual.proof.includes("rcases hPhysical.2 with hFlat | hGrow")&&actual.proof.includes("Nat.zero_ne_one (hFlat.1.symm.trans hCarry)")&&actual.proof.includes("exact hGrow"));
const apis=[["supplier","two_thirteen_eleven_inverse",7],["supplier","no_three_step_nongrowing_prefix",8],["incoming","five_seven_four_predecessor",7],["prefix","prefix_width_ge_five",9],["prefix","input_width_ge_four",9],["prefix","canonical_columns_agree",7],["foundation","admissible_next",3],["foundation","canonical_admissible",4],["foundation","canonical_exists",2],["foundation","iterPairs_representation",7],["foundation","representation_next",6],["foundation","carry_congr_upto",4],["foundation","orbit_add",3],["foundation","orbit_positive",3],["foundation","numeric196_width_bounds",1]];
ck("exact_supplier_and_foundation_api_arities",apis.every(([k,n,c])=>theorem(input[k].body,n).names.length===c),apis);
const privateNames=[...s.matchAll(/\bprivate theorem\s+(\w+)/g)].map(m=>m[1]),privateCounts=privateNames.map(n=>({name:n,nat_variables:[...theorem(input.source.body,n).header.matchAll(/\(([^()]*)\s*:\s*Nat\)/g)].reduce((v,m)=>v+m[1].trim().split(/\s+/).length,0)}));
ck("small_private_arithmetic_contexts",privateCounts.every(x=>x.nat_variables<=2),privateCounts);
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
