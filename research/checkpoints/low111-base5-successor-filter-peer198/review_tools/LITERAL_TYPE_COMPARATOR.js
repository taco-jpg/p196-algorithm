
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
