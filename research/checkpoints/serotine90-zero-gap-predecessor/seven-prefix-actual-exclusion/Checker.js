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

const checks=[];
function ck(name,ok,details){checks.push({name,pass:!!ok,details});}
function decl(name){const p=theorem(input.source.body,name),s=stripComments(input.source.body),at=s.indexOf(" := by",s.indexOf("theorem "+name))+6,tail=s.slice(at),m=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(tail);p.proof=m?tail.slice(0,m.index):tail;return p;}
function unparen(s){s=s.trim();if(s[0]==="("){const b=balancedAt(s,0);if(b.end===s.length)return unparen(b.inner);}return s;}
function splitTop(s,token){s=s.trim();let depth=0,start=0,out=[];for(let j=0;j<s.length;j++){if("([{".includes(s[j]))depth++;if(")]}".includes(s[j]))depth--;if(depth===0&&s.slice(j,j+token.length)===token){out.push(s.slice(start,j).trim());start=j+token.length;j+=token.length-1;}}out.push(s.slice(start).trim());return out;}
const source=stripComments(input.source.body),auditSource=stripComments(input.audit.body);
const expected=[["seven_prefix_width_ge_thirteen",4],["seven_prefix_inverse",4],["no_two_step_seven_prefix",3],["numeric_two_step_no_seven_prefix",5],["actual196_after_two_no_seven_prefix",5]];
const examples=[...auditSource.matchAll(/\bexample\b/g)];
ck("five_full_imported_contracts",examples.length===5&&expected.every(([name,arity],j)=>{const start=examples[j].index+7,colon=colonAt(auditSource,start),marker=" :=\n  "+name,end=auditSource.indexOf(marker,colon),p=decl(name);if(end<0)return false;const line=auditSource.slice(end+4).split("\n")[0].trim();return norm(auditSource.slice(start,colon))===norm(p.header)&&norm(auditSource.slice(colon+1,end))===norm(p.result)&&p.names.length===arity&&line===name+" "+p.names.join(" ");}),expected);
const wantedImports=["GrowingHighZeroPredecessorBound","Earlier000FiveSevenFourIncoming","Earlier000TwoThirteenElevenSevenColumnObstruction"].map(n=>"import P196.Direct196Nongrowth."+n);
ck("exact_three_direct_imports",JSON.stringify(source.match(/^import\s+\S+/gm))===JSON.stringify(wantedImports),wantedImports);
ck("no_unproved_or_native_shortcuts",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(source)));
ck("public_solver_zero",expected.every(([n])=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(n).proof))));
ck("all_public_axiom_requests",expected.every(([n])=>source.includes("#print axioms "+n)&&auditSource.includes("#print axioms "+n)));
const oldResult=theorem(input.incoming.body,"five_seven_four_predecessor").result,oldRest=unparen(splitTop(oldResult,"∧")[1]),oldFlat=unparen(splitTop(oldRest,"∨")[0]),newParts=splitTop(decl("seven_prefix_inverse").result,"∧"),newFlat=unparen(newParts[1]);
ck("literal_entire_old_flat_conjunction_retained",norm(oldFlat)===norm(newFlat),{old_flat:oldFlat,new_flat:newFlat});
const clauses=splitTop(oldFlat,"∧"),p3=source.match(/have hLow3 :[^\n]+:= hFlat((?:\.2)*)(\.1)?/),b3=source.match(/have hBack3 :[^\n]+:= hFlat((?:\.2)*)(\.1)?/);
ck("same_row_old_low_and_back_ports",clauses.length===11&&p3&&b3&&(p3[1].match(/\.2/g)||[]).length===7&&(b3[1].match(/\.2/g)||[]).length===10&&norm(clauses[7])==="carryq3=1"&&norm(clauses[10])==="carryq(L-3)=1",{flat_clauses:clauses});
const apis=[["growing","growing_no_thirteen_twelve_zero",6],["incoming","five_seven_four_predecessor",7],["obstruction","no_output_prefix_two_thirteen_eleven_fifteen_six_six_zero",11],["prefix","even_no_overflow_inverse",10],["prefix","canonical_columns_agree",7],["foundation","admissible_next",3],["foundation","canonical_admissible",4],["foundation","canonical_exists",2],["foundation","iterPairs_representation",7],["foundation","orbit_positive",3],["foundation","orbit_add",3]];
ck("exact_reused_provider_declared_arities",apis.every(([key,n,a])=>theorem(input[key].body,n).names.length===a),apis);
let scalarOk=true,scalarCases=[];
for(const z of [{out:11,low:1,back:1,wantA:15,wantB:0,wantLow:1},{out:13,low:1,back:0,wantA:6,wantB:0,wantLow:0}]){let hits=[];for(let a=0;a<=19;a++)for(let b=0;b<=1;b++)if(Math.floor((a+b)/10)===z.back&&(a+z.low)%10+(a+b)%10===z.out){hits.push({a,b,low:Math.floor((a+z.low)/10)});scalarOk&&=a===z.wantA&&b===z.wantB&&Math.floor((a+z.low)/10)===z.wantLow;}scalarCases.push({hypotheses:z,hits});}
ck("two_new_scalar_helpers",scalarOk&&scalarCases.every(x=>x.hits.length===1),scalarCases);
const pattern=[5,7,4,11,13,12,0],smallWidths=[];
for(let w=7;w<13;w++)smallWidths.push({width:w,reflected_zero_index:w-1-6,coefficient:pattern[w-1-6]});
ck("all_small_width_cases_reflect_zero_to_positive",smallWidths.every(x=>x.reflected_zero_index<6&&x.coefficient>0)&&source.includes("7 ≤ L ∧ q 0 = 5")&&decl("seven_prefix_width_ge_thirteen").proof.includes("small_reflection_index"),smallWidths);
let states=[{a:[],low:[0],back:[0]}];
for(const out of pattern){const next=[];for(const st of states)for(let a=0;a<=18;a++)for(let b=0;b<=1;b++)if(Math.floor((a+b)/10)===st.back.at(-1)&&(a+st.low.at(-1))%10+(a+b)%10===out)next.push({a:st.a.concat(a),low:st.low.concat(Math.floor((a+st.low.at(-1))/10)),back:st.back.concat(b)});states=next;}
ck("unique_nongrowing_seven_prefix_and_ports",states.length===1&&JSON.stringify(states[0])===JSON.stringify({a:[2,13,11,15,6,6,0],low:[0,0,1,1,1,0,0,0],back:[0,1,1,1,0,0,0,0]}),states);
const raw=decl("no_two_step_seven_prefix"),inv=decl("seven_prefix_inverse"),numeric=decl("numeric_two_step_no_seven_prefix"),actual=decl("actual196_after_two_no_seven_prefix");
ck("same_row_two_step_composition",norm(raw.header)==="(q:Nat→Nat)(L:Nat)(ha:AdmissibleLq)"&&raw.proof.includes("seven_prefix_inverse (nextColumns q L) (nextWidth q L) hNext hp")&&raw.proof.includes("width_before_twelve L (nextWidth q L)")&&raw.proof.includes("q L ha (seven_of_eleven L hL) h0 h1 h2 h3 h4 h5 h6"));
ck("growth_exclusion_uses_active_tail_on_same_row",source.includes("q L 4 ha hcOne hIndex")&&source.includes("⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩")&&source.includes("width_before_thirteen L (nextWidth q L)")&&inv.proof.includes("even_no_overflow_inverse q L 5 6")&&inv.proof.includes("even_no_overflow_inverse q L 6 0"));
ck("whole_numeric_canonical_transport",numeric.proof.includes("iterPairs_representation n e q W 2 he (fun _ _ => rfl)")&&numeric.proof.includes("(orbit n 2) f d (iterPairs q W 2).1 L hf hd")&&numeric.proof.includes("(hRep i hi').symm.trans (hColumns i hi')")&&numeric.proof.includes("hWidth.symm ▸ hi"));
ck("actual196_exact_age_and_original_header",norm(actual.header)==="(T:Nat)(hT:2≤T)(d:Nat→Nat)(L:Nat)(hd:Canonical(orbit196T)dL)"&&actual.proof.includes("LychrelCertificates.orbit_add 196 (T - 2) 2")&&actual.proof.includes("rw [two_age T hT] at hTime")&&actual.proof.includes("(orbit_positive 196 (by decide) (T - 2)) d L hCanonical")&&norm(actual.result)==="¬SevenPrefix(columnSumdL)L");
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
