
function decls(s) {
  const starts=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)/gm)];
  return starts.map(m=>{
    let i=m.index+m[0].length,depth=0,assignment=-1;
    for(;i<s.length-1;i++){
      const c=s[i];
      if("([{".includes(c))depth++;
      else if(")]}".includes(c))depth--;
      if(depth===0&&s.slice(i,i+2)===":="){assignment=i;break;}
    }
    if(assignment<0)throw Error("No top-level declaration assignment: "+m[3]);
    const after=s.slice(assignment+2),rel=after.search(/\n(?:(?:private )?(?:theorem|def) |#print|#check|end )/);
    const end=rel<0?s.length:assignment+2+rel;
    return {name:m[3],kind:m[2],private:!!m[1],header:s.slice(m.index,assignment).trimEnd(),body:s.slice(assignment+2,end).trimEnd(),block:s.slice(m.index,end).trimEnd()};
  });
}

function telescope(header) {
 const first=header.search(/\b(?:theorem|def) [^\s(:]+/);
 let s=header.slice(first).replace(/^(?:theorem|def) [^\s(:]+/,""),i=0,args=[],groups=[];
 while(i<s.length){
  while(/\s/.test(s[i]||""))i++;
  if(!"([{".includes(s[i]||"\0"))break;
  const start=i,stack=[s[i++]];while(i<s.length&&stack.length){let ch=s[i++];if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch))stack.pop();}
  const group=s.slice(start,i),inner=group.slice(1,-1),colon=inner.indexOf(":");
  if(colon<0)throw Error("binder colon");
  const names=inner.slice(0,colon).trim().split(/\s+/);args.push(...names);groups.push(group);
 }
 while(/\s/.test(s[i]||""))i++;
 if(s[i]!==":")throw Error("result colon");
 return {args,groups,telescope:s.slice(0,i),result:s.slice(i+1).trim()};
}
function balanced(s){const stack=[];for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(ch))return false;}}return stack.length===0;}
function compact(s){return s.replace(/\s+/g," ").trim();}


function expandAliases(source,templates) {
 let current=source;
 for(const [key,definition] of Object.entries(templates)){
  const pattern=/[A-Za-z_][A-Za-z0-9_'.]*/g;
  let result="",cursor=0,match;
  while((match=pattern.exec(current))!==null){
   if(match[0]!==key)continue;
   let end=pattern.lastIndex,values=[];
   for(let a=0;a<definition.args.length;a++){
    while(/\s/.test(current[end]||""))end++;
    let start=end;
    if(current[end]==="("){
     let depth=1;end++;
     while(end<current.length&&depth){if(current[end]==="(")depth++;else if(current[end]===")")depth--;end++;}
     if(depth)throw Error("unbalanced argument "+key);
    }else{
     const atom=current.slice(end).match(/^(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/);
     if(!atom)throw Error("missing argument "+key);end+=atom[0].length;
    }
    values.push(current.slice(start,end));
   }
   const substitutions=Object.fromEntries(definition.args.map((name,i)=>[name,values[i]]));
   const body=definition.body.replace(/[A-Za-z_][A-Za-z0-9_]*/g,token=>substitutions[token]??token);
   result+=current.slice(cursor,match.index)+"("+body+")";cursor=end;pattern.lastIndex=end;
  }
  current=result+current.slice(cursor);
 }
 return current;
}


function leanTypeAST(s) {
 const tokens=s.match(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-])/g)||[];
 const rest=s.replace(/(?:[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[∀∃¬∧∨→↔≤≥≠=<>+*\/%:,()\[\]{}-]|\s)/g,"");
 if(rest)throw Error("Unsupported type text "+rest.slice(0,50));
 const prec={"→":20,"↔":20,"∨":30,"∧":35,"=":40,"≠":40,"<":40,"≤":40,">":40,"≥":40,"+":65,"-":65,"*":70,"/":70,"%":70};
 const right=new Set(["→","↔","∨","∧"]);let at=0;
 const atomStart=t=>!!t&&(t==="("||t==="∀"||t==="∃"||t==="¬"||/^[A-Za-z_0-9]/.test(t));
 function atom(){
  const t=tokens[at++];
  if(t==="("){const x=expr(0);if(tokens[at++]!==")")throw Error("Missing )");return x;}
  if(t==="∀"||t==="∃"){const bind=[];while(at<tokens.length&&tokens[at]!==",")bind.push(tokens[at++]);if(tokens[at++]!==",")throw Error("Missing quantifier comma");return {op:t,bind,body:expr(0)};}
  if(t==="¬")return {op:"¬",arg:expr(80)};
  if(t&&/^[A-Za-z_0-9]/.test(t))return {atom:t};
  throw Error("Unexpected atom "+t);
 }
 function expr(min){
  let left=atom();
  while(at<tokens.length){
   const t=tokens[at];
   if(atomStart(t)&&100>=min){const value=expr(101);left=left.op==="app"?{op:"app",head:left.head,args:[...left.args,value]}:{op:"app",head:left,args:[value]};continue;}
   const p=prec[t];if(p===undefined||p<min)break;at++;const r=expr(p+(right.has(t)?0:1));left={op:t,left,right:r};
  }
  return left;
 }
 const ast=expr(0);if(at!==tokens.length)throw Error("Unconsumed token "+tokens[at]+" at "+at);return ast;
}


function flattenLeadingLets(text){
 let s=text.trim(), changed=false;
 const env={};
 for(;;){
  const m=s.match(/^let\s+([A-Za-z_][A-Za-z0-9_]*)\s*:=\s*([^\n]+)\n/);
  if(!m)break;
  const value=m[2].replace(/[A-Za-z_][A-Za-z0-9_]*/g,t=>env[t]??t);
  env[m[1]]="("+value+")";
  s=s.slice(m[0].length).trimStart();changed=true;
 }
 if(changed)s=s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,t=>env[t]??t);
 return s;
}
function eraseLiteralLets(text){
 let s=flattenLeadingLets(text);
 for(let round=0;round<40;round++){
  const m=/\(\s*let\b/.exec(s);
  if(!m)return s;
  let d=1,end=m.index+1;
  for(;end<s.length&&d;end++){if(s[end]==="(")d++;else if(s[end]===")")d--;}
  if(d)throw Error("unclosed let block");
  const body=s.slice(m.index+1,end-1);
  const flat=flattenLeadingLets(body);
  if(flat===body.trim())throw Error("unrecognized let syntax");
  s=s.slice(0,m.index)+"("+flat+")"+s.slice(end);
 }
 throw Error("too many literal lets");
}
function expandExactType(text,templates,expandAliases){
 const ts=Object.fromEntries(Object.entries(templates).map(([k,v])=>[k,{args:v.args,body:flattenLeadingLets(v.body)}]));
 let s=eraseLiteralLets(text);
 for(let n=0;n<20;n++){
  const next=eraseLiteralLets(expandAliases(s,ts));
  if(next===s)return s;
  s=next;
 }
 throw Error("alias expansion depth");
}
function canonicalTypeAST(ast,env={},depth=0){
 if(ast.atom!==undefined)return {atom:env[ast.atom]??ast.atom};
 if(ast.op==="∀"||ast.op==="∃"){
  const next={...env};
  const names=ast.bind.filter(t=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(t));
  if(names.length!==ast.bind.length)throw Error("typed quantifier unsupported here");
  const bind=names.map((name,i)=>{const label="$"+depth+"_"+i;next[name]=label;return label;});
  return {op:ast.op,bind,body:canonicalTypeAST(ast.body,next,depth+1)};
 }
 if(ast.op==="app"){
  let head=canonicalTypeAST(ast.head,env,depth);
  const args=ast.args.map(x=>canonicalTypeAST(x,env,depth));
  if(head.op==="app")return {op:"app",head:head.head,args:[...head.args,...args]};
  return {op:"app",head,args};
 }
 if(ast.arg)return {op:ast.op,arg:canonicalTypeAST(ast.arg,env,depth)};
 const left=canonicalTypeAST(ast.left,env,depth),right=canonicalTypeAST(ast.right,env,depth);
 const num=x=>x&&typeof x.atom==="string"&&/^[0-9]+$/.test(x.atom)?Number(x.atom):null;
 if(ast.op==="+"){
  const a=num(left),b=num(right);
  if(a!==null&&b!==null)return {atom:String(a+b)};
  if(a===0)return right;if(b===0)return left;
  if(b!==null&&left.op==="+"&&num(left.right)!==null)
   return {op:"+",left:left.left,right:{atom:String(num(left.right)+b)}};
 }
 return {op:ast.op,left,right};
}
function exactTypeEqual(a,b,templates,expandAliases,leanTypeAST){
 const ea=expandExactType(a,templates,expandAliases),eb=eraseLiteralLets(b);
 const ca=canonicalTypeAST(leanTypeAST(ea)),cb=canonicalTypeAST(leanTypeAST(eb));
 return {pass:JSON.stringify(ca)===JSON.stringify(cb),expanded_source:ea,expanded_literal:eb,source_ast:ca,literal_ast:cb};
}

function eraseScopedLiteralLets(text, inherited = {}) {
 const s=text.trim();
 const leading=/^let\s+([A-Za-z_][A-Za-z0-9_]*)\s*:=\s*([^\n]+)\n/.exec(s);
 if(leading){
  const value="("+eraseScopedLiteralLets(leading[2],inherited)+")";
  return eraseScopedLiteralLets(s.slice(leading[0].length),{...inherited,[leading[1]]:value});
 }
 let out="",i=0;
 while(i<s.length){
  const ch=s[i];
  if(ch==="("){
   let end=i+1,depth=1;
   for(;end<s.length&&depth;end++){if(s[end]==="(")depth++;else if(s[end]===")")depth--;}
   if(depth)throw Error("Unclosed scoped literal parentheses");
   out+="("+eraseScopedLiteralLets(s.slice(i+1,end-1),inherited)+")";i=end;continue;
  }
  if(ch==="∀"||ch==="∃"){
   const comma=s.indexOf(",",i+1);
   if(comma<0)throw Error("Missing scoped quantifier comma");
   const bind=s.slice(i+1,comma).trim().split(/\s+/);
   if(bind.some(n=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)))throw Error("Unsupported scoped quantifier");
   const inner={...inherited};for(const n of bind)delete inner[n];
   out+=s.slice(i,comma+1)+eraseScopedLiteralLets(s.slice(comma+1),inner);
   return out;
  }
  const token=/^[A-Za-z_][A-Za-z0-9_'.]*/.exec(s.slice(i));
  if(token){
   if(token[0]==="let"){out+=eraseScopedLiteralLets(s.slice(i),inherited);return out;}
   out+=inherited[token[0]]??token[0];i+=token[0].length;continue;
  }
  out+=ch;i++;
 }
 return out;
}
function expandScopedType(text,templates,expandAliases){
 const ts=Object.fromEntries(Object.entries(templates).map(([k,v])=>[k,{args:v.args,body:eraseScopedLiteralLets(v.body)}]));
 let s=eraseScopedLiteralLets(text);
 for(let i=0;i<30;i++){
  const next=eraseScopedLiteralLets(expandAliases(s,ts));
  if(next===s)return s;
  s=next;
 }
 throw Error("Scoped alias expansion depth");
}
function exactScopedTypeEqual(a,b,templates,expandAliases,leanTypeAST,canonicalTypeAST){
 const source=expandScopedType(a,templates,expandAliases),literal=eraseScopedLiteralLets(b);
 const source_ast=canonicalTypeAST(leanTypeAST(source)),literal_ast=canonicalTypeAST(leanTypeAST(literal));
 return {pass:JSON.stringify(source_ast)===JSON.stringify(literal_ast),expanded_source:source,expanded_literal:literal,source_ast,literal_ast};
}

function reviewBounded(input) {
 const {source,audit,parentSource,parentAudit,templates,expected}=input;
 const rows=[]; const check=(name,pass,detail)=>rows.push({name,passed:!!pass,detail});
 const S=decls(source),A=decls(audit),names=expected.names;
 const publicS=S.filter(x=>x.kind==="theorem"&&!x.private);
 const literals=A.filter(x=>x.kind==="theorem");
 check("exact direct import",source.match(/^import .+$/gm).join("\n")==="import OneEightLow111OneFourNineFourteenProgress");
 check("exact audit import",audit.match(/^import .+$/gm).join("\n")==="import OneEightLow111OneFourNineBoundedRun");
 check("four public endpoints",JSON.stringify(publicS.map(x=>x.name))===JSON.stringify(names));
 check("four literal endpoints",JSON.stringify(literals.map(x=>x.name))===JSON.stringify(names.map(n=>"literal_"+n)));
 const comparisons=[];
 for(let j=0;j<names.length;j++){
  const name=names[j],s=publicS.find(x=>x.name===name),a=literals.find(x=>x.name==="literal_"+name);
  const st=telescope(s.header),at=telescope(a.header);
  check(name+": public arity",st.args.length===expected.arities[j],st.args);
  check(name+": identical literal argument names",JSON.stringify(st.args)===JSON.stringify(at.args));
  const inputMatches=st.groups.map((g,i)=>exactScopedTypeEqual(g.slice(g.indexOf(":")+1,-1),at.groups[i].slice(at.groups[i].indexOf(":")+1,-1),templates,expandAliases,leanTypeAST,canonicalTypeAST).pass);
  check(name+": complete input contracts",inputMatches.every(Boolean),inputMatches.length);
  const eq=exactScopedTypeEqual(st.result,at.result,templates,expandAliases,leanTypeAST,canonicalTypeAST);
  check(name+": complete result contract",eq.pass);
  check(name+": exact full application",a.body.includes("have result := "+name+" "+st.args.join(" ")));
  comparisons.push({name,arity:st.args.length,input_groups:inputMatches.length,inputs_exact:inputMatches.every(Boolean),result_exact:eq.pass,source_type:st.result,literal_type:at.result});
 }
 const old=decls(parentSource).find(x=>x.name==="same_low111_one_q_four_nine_fourteen_progress");
 const now=publicS.at(-1);
 check("unchanged original26 source telescope",compact(telescope(old.header).telescope)===compact(telescope(now.header).telescope));
 const oldA=decls(parentAudit).find(x=>x.name==="literal_same_low111_one_q_four_nine_fourteen_progress");
 check("unchanged original26 literal telescope",compact(telescope(oldA.header).telescope)===compact(telescope(literals.at(-1).header).telescope));
 const ns=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no unproved or bypass token",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(ns+"\n"+audit)));
 check("explicit elaboration configuration",[source,audit].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 check("ordered eight source queries",JSON.stringify(source.match(/^#(?:check|print axioms) .+$/gm))===JSON.stringify(names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 check("ordered sixteen literal queries",JSON.stringify(audit.match(/^#(?:check|print axioms) .+$/gm))===JSON.stringify(names.flatMap(n=>["#check "+n,"#print axioms "+n,"#check literal_"+n,"#print axioms literal_"+n])));
 check("whole previous result retained",now.body.includes("refine ⟨previous,?_⟩"));
 check("same selected witness reused",now.body.includes("previous.2 qFour")&&now.body.includes("⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,ports,progress,?_⟩"));
 check("bounded run definition retains future obligations",source.includes("HighFutureObligations U L ∧\n    ∃ last, k≤last ∧ last≤k+1 ∧ last+1<W"));
 check("following U bound is16",source.includes("U (((i+1)+1)+1)≤16"));
 check("lower and zero exits retained",source.includes("by_cases zero : base=0")&&source.includes("LowerMismatch P W (last+1) ∧ U (last+1)=8"));
 check("actual finite-exit supplier reused on same predecessor",source.includes("same_head_ten_transient_finite_positive_exit\n        P U W (last+1)"));
 return {checks:rows,total:rows.length,passed:rows.filter(r=>r.passed).length,comparisons};
}
if (typeof module !== "undefined") module.exports = {reviewBounded};
