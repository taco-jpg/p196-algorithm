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
const source=stripComments(input.source.body),auditSource=stripComments(input.audit.body);
const expected=[["growing_high_zero_preceding_le",8],["growing_no_thirteen_twelve_zero",6],["threshold_ten_counterexample",0]];
const examples=[...auditSource.matchAll(/\bexample\b/g)];
ck("three_full_imported_contracts",examples.length===3&&expected.every(([name,arity],j)=>{const start=examples[j].index+7,colon=colonAt(auditSource,start),marker=" :=\n  "+name,end=auditSource.indexOf(marker,colon),p=decl(name);if(end<0)return false;const line=auditSource.slice(end+4).split("\n")[0].trim();return norm(auditSource.slice(start,colon))===norm(p.header)&&norm(auditSource.slice(colon+1,end))===norm(p.result)&&p.names.length===arity&&line===name+(arity?" "+p.names.join(" "):"");}),expected);
ck("sole_foundation_import",source.match(/^import\s+\S+/gm)?.join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("no_unproved_or_native_shortcuts",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(source)));
ck("public_solver_zero",expected.every(([name])=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(name).proof))));
ck("all_public_axiom_requests",expected.every(([name])=>source.includes("#print axioms "+name)&&auditSource.includes("#print axioms "+name)));
const apis=[["next_zero_overflow",7],["carry_bounded",3],["output_bounded",2],["folded_emission_overflow",5],["folded_carry_transition",5],["folded_delay_update",5]];
ck("foundation_api_declared_arities",apis.every(([n,a])=>theorem(input.foundation.body,n).names.length===a),apis);
let scalarCount=0,scalarOk=true;
for(let a=0;a<=18;a++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++)if((a+b)%10===0&&(a+c)%10>=2){scalarCount++;scalarOk&&=a===9&&c===0&&b===1;}
ck("zero_back_large_front_finite_model",scalarOk,{satisfying_cases:scalarCount});
let prevCount=0,prevOk=true;
for(let a=0;a<=18;a++)for(let c=0;c<=1;c++)for(let d=2;d<=9;d++)if((a+1)%10===d&&Math.floor((a+c)/10)===0){prevCount++;prevOk&&=(a+c)%10<=d;}
ck("previous_front_bounded_finite_model",prevOk,{satisfying_cases:prevCount});
const word=source.match(/\(\[([^\]]+)\] : List Nat\)\.getD i 0/)[1].split(",").map(x=>Number(x.trim()));
const carries=[0],digits=[];for(const a of word){digits.push((a+carries.at(-1))%10);carries.push(Math.floor((a+carries.at(-1))/10));}
const extended=digits.concat(carries.at(-1)),output=extended.map((x,j)=>x+extended[extended.length-1-j]);
ck("threshold10_closed_counterexample",word.length===12&&word[0]>0&&word.every((x,j)=>x<=18&&x===word[word.length-1-j])&&carries.at(-1)===1&&output[1]===18&&output[2]===10&&output[3]===0,{word,carries,digits,output});
ck("proof_scope_active_same_row",decl("growing_high_zero_preceding_le").header.includes("(hIndex : i + 2 < L + 1)")&&decl("growing_high_zero_preceding_le").header.includes("11 ≤ nextColumns q L (i + 1)")&&decl("growing_high_zero_preceding_le").proof.includes("next_zero_overflow q L (i + 2)")&&!source.includes("orbit"));
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
