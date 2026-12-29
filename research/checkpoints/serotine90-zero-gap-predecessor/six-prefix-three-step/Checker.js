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
const source=stripComments(input.source.body),auditSource=stripComments(input.audit.body);
function decl(name){const p=theorem(input.source.body,name),at=source.indexOf(" := by",source.indexOf("theorem "+name))+6,t=source.slice(at),m=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(t);p.proof=m?t.slice(0,m.index):t;return p;}
function unparen(s){s=s.trim();if(s[0]==="("){const b=balancedAt(s,0);if(b.end===s.length)return unparen(b.inner);}return s;}
function splitTop(s,token){s=s.trim();let depth=0,start=0,out=[];for(let j=0;j<s.length;j++){if("([{".includes(s[j]))depth++;if(")]}".includes(s[j]))depth--;if(depth===0&&s.slice(j,j+token.length)===token){out.push(s.slice(start,j).trim());start=j+token.length;j+=token.length-1;}}out.push(s.slice(start).trim());return out;}

const expected=[["two_thirteen_eleven_fifteen_inverse",8],["nongrowing_five_seven_four_eleven_inverse",9],["no_three_step_nongrowing_four_prefix",9],["growing_five_seven_four_eleven_eighteen_sixth_ge_eight",10],["six_prefix_width_ge_eleven",4],["no_three_step_six_prefix",3],["numeric_three_step_no_six_prefix",5],["actual196_after_three_no_six_prefix",5]];
const examples=[...auditSource.matchAll(/\bexample\b/g)];
ck("eight_full_imported_contracts",examples.length===8&&expected.every(([name,arity],j)=>{const start=examples[j].index+7,c=colonAt(auditSource,start),end=auditSource.indexOf(" :=\n  "+name,c),p=decl(name);return end>=0&&norm(auditSource.slice(start,c))===norm(p.header)&&norm(auditSource.slice(c+1,end))===norm(p.result)&&p.names.length===arity&&auditSource.slice(end+4).split("\n")[0].trim()===name+" "+p.names.join(" ");}),expected);
ck("exact_two_direct_imports_and_selected_574",JSON.stringify(source.match(/^import\s+\S+/gm))===JSON.stringify(["import P196.Direct196Nongrowth.Earlier000OneSixFifteenFourthBound","import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncoming"])&&input.incoming.git_blob==="b5c9e317e9e3ac4c60ed3b306898cd663384b31b"&&input.oneSix.git_blob==="011dcbe39458863085ea85f19bd6196c055d177a");
ck("source_safety_and_public_solver_zero",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(source))&&expected.every(([n])=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(n).proof))));
ck("all_axiom_requests",expected.every(([n])=>source.includes("#print axioms "+n)&&auditSource.includes("#print axioms "+n)));
const oldResult=theorem(input.incoming.body,"five_seven_four_predecessor").result,branches=splitTop(unparen(splitTop(oldResult,"∧")[1]),"∨"),oldFlat=unparen(branches[0]),oldGrow=splitTop(unparen(branches[1]),"∧");
ck("literal_old_flat_eleven_ports_retained",norm(oldFlat)===norm(unparen(splitTop(decl("nongrowing_five_seven_four_eleven_inverse").result,"∧")[0])),oldFlat);
const caseStart=source.indexOf("  have hThirdCases :"),caseEnd=source.indexOf(" := by",caseStart);
ck("exact_correlated_growing_third_case_reused",norm(source.slice(caseStart+"  have hThirdCases :".length,caseEnd))===norm(unparen(oldGrow[5]))&&decl("growing_five_seven_four_eleven_eighteen_sixth_ge_eight").proof.includes("hGrow.2.2.2.2.2.1"));
function inversePrefix(out,grow){let states=[{a:[],low:[0],back:[grow?1:0],delay:1}];for(let i=0;i<out.length;i++){const next=[];for(const s of states)for(let a=i===0?1:0;a<=18;a++)for(let b=0;b<=1;b++){if(Math.floor((a+b)/10)!==s.back.at(-1))continue;const c=Math.floor((a+s.low.at(-1))/10),emit=grow?(a+s.low.at(-1))%10+s.delay:(a+s.low.at(-1))%10+(a+b)%10;if(emit===out[i])next.push({a:s.a.concat(a),low:s.low.concat(c),back:s.back.concat(b),delay:(a+b)%10});}states=next;}return states;}
const b4=inversePrefix([2,13,11,15],false),flat=inversePrefix([5,7,4,11],false),grow=inversePrefix([5,7,4,11,18],true);
ck("exact_new_four_column_inverse",b4.length===1&&b4[0].a.join()==="1,6,15,17"&&b4[0].low.join()==="0,0,0,1,1"&&b4[0].back.join()==="0,0,1,1,0"&&norm(decl("two_thirteen_eleven_fifteen_inverse").result).includes("(q0=1∧q1=6∧q2=15∧q3=17)"),b4);
ck("exact_nongrowing_57411_inverse",flat.length===1&&flat[0].a.join()==="2,13,11,15"&&flat[0].low.join()==="0,0,1,1,1"&&flat[0].back.join()==="0,1,1,1,0"&&norm(decl("nongrowing_five_seven_four_eleven_inverse").result).endsWith("(q3=15∧carryq4=1∧carryq(L-4)=0)"),flat);
ck("growing_next_delay_minimum_eight",grow.length===10&&grow.every(s=>s.delay>=8)&&norm(decl("growing_five_seven_four_eleven_eighteen_sixth_ge_eight").result)==="8≤nextColumnsqL5",{state_count:grow.length,delays:grow.map(s=>s.delay)});
const small=[];for(let w=6;w<11;w++)small.push({w,mirror:w-1-5,coefficient:[5,7,4,11,18][w-1-5]});
ck("all_small_output_widths_handled",small.every(x=>x.mirror>=0&&x.mirror<5&&x.coefficient!==2)&&source.includes("6 ≤ L ∧ q 0 = 5")&&source.includes("q 4 = 18 ∧ q 5 = 2"),small);
let scalars=true,scalarCounts=[];
for(const kind of ["eleven_after_two","eleven_after_eleven","eighteen_after_nine","eighteen_after_eighteen"]){let count=0;for(let a=0;a<=18;a++)for(let b=0;b<=1;b++)for(let z=0;z<=1;z++){let pre,post;if(kind==="eleven_after_two"){pre=b===Math.floor((a+z)/10)&&11===a%10+(2+b)%10;post=a===9&&z===0||a===18;}else if(kind==="eleven_after_eleven"){pre=b===Math.floor((a+z)/10)&&11===(a+1)%10+(11+b)%10;post=a===18;}else if(kind==="eighteen_after_nine"){pre=b===0&&0===Math.floor((a+z)/10)&&18===a%10+9;post=(a+z)%10>=8;}else{pre=b===Math.floor((a+z)/10)&&18===(a+1)%10+(18+b)%10;post=(a+z)%10>=8;}if(pre){count++;scalars&&=post;}}scalarCounts.push({kind,count});}
ck("four_new_small_growing_scalar_models",scalars&&scalarCounts.map(x=>x.count).join()==="3,2,1,2",scalarCounts);
const flat3=decl("no_three_step_nongrowing_four_prefix"),all3=decl("no_three_step_six_prefix"),num=decl("numeric_three_step_no_six_prefix"),actual=decl("actual196_after_three_no_six_prefix");
ck("nongrowing_three_step_same_row_composition",flat3.header.includes("(hc : carry (iterPairs q L 2).2 (iterPairs q L 2).1 = 0)")&&flat3.proof.includes("nongrowing_five_seven_four_eleven_inverse")&&flat3.proof.includes("two_thirteen_eleven_fifteen_inverse")&&flat3.proof.includes("q L ha hL hA0 hA1 hA2 hA3"));
ck("arbitrary_original_width_no_three_step",norm(all3.header)==="(q:Nat→Nat)(L:Nat)(ha:AdmissibleLq)"&&all3.proof.includes("width_before_eleven")&&all3.proof.includes("width_before_ten")&&all3.proof.includes("width_before_nine")&&all3.proof.includes("four_of_eight L hWidth0")&&all3.proof.includes("six_of_ten _ hWidth2")&&all3.proof.includes("hFalse (hp.2.2.2.2.2.2 ▸ hLower)"));
ck("whole_exact_numeric_three_step_transport",num.proof.includes("iterPairs_representation n e q W 3 he (fun _ _ => rfl)")&&num.proof.includes("(orbit n 3) f d (iterPairs q W 3).1 L hf hd")&&num.proof.includes("(hRep i hi').symm.trans (hColumns i hi')"));
ck("actual196_exact_age_three_header",norm(actual.header)==="(T:Nat)(hT:3≤T)(d:Nat→Nat)(L:Nat)(hd:Canonical(orbit196T)dL)"&&actual.proof.includes("LychrelCertificates.orbit_add 196 (T - 3) 3")&&actual.proof.includes("rw [three_age T hT] at hTime")&&actual.proof.includes("(orbit_positive 196 (by decide) (T - 3)) d L hCanonical"));
const apis=[["oneSix","no_output_one_six_fifteen_seventeen",8],["incoming","five_seven_four_predecessor",7],["prefix","even_no_overflow_inverse",10],["prefix","overflow_outer_two_second_le_eleven",6],["prefix","canonical_columns_agree",7],["foundation","iterPairs_representation",7],["foundation","admissible_next",3],["foundation","canonical_admissible",4],["foundation","orbit_add",3],["foundation","orbit_positive",3]];
ck("exact_supplier_api_arities",apis.every(([k,n,a])=>theorem(input[k].body,n).names.length===a),apis);
const privateNames=[...source.matchAll(/private theorem ([A-Za-z0-9_]+)/g)].map(m=>m[1]),counts=privateNames.map(n=>({name:n,nat_variables:[...theorem(input.source.body,n).header.matchAll(/\(([A-Za-z0-9_ ]+) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0)}));
ck("private_arithmetic_contexts_at_most_three_nats",counts.every(x=>x.nat_variables<=3),counts);
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
