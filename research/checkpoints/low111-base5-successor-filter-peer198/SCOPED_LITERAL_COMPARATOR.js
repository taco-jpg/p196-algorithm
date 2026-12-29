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
