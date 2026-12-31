
function maskLean(raw){
 let out=raw.split(""),block=0,line=false,str=false;
 for(let i=0;i<raw.length;i++){
  const c=raw[i],n=raw[i+1];
  if(line){if(c==="\n")line=false;else out[i]=" ";continue;}
  if(block){if(c==="/"&&n==="-"){out[i]=out[i+1]=" ";block++;i++;}else if(c==="-"&&n==="/"){out[i]=out[i+1]=" ";block--;i++;}else if(c!=="\n")out[i]=" ";continue;}
  if(str){if(c==="\\"){out[i]=" ";if(i+1<raw.length)out[++i]=" ";}else if(c==='"'){str=false;out[i]=" ";}else if(c!=="\n")out[i]=" ";continue;}
  if(c==="-"&&n==="-"){out[i]=out[i+1]=" ";line=true;i++;}
  else if(c==="/"&&n==="-"){out[i]=out[i+1]=" ";block=1;i++;}
  else if(c==='"'){str=true;out[i]=" ";}
 }
 if(block||str)throw Error("Unclosed Lean comment or string");
 return out.join("");
}
function sourceDescriptor(raw,module){
 const masked=maskLean(raw),stack=[],decls=[],printRows=[];let ns="";
 for(const [i,line] of masked.split("\n").entries()){
  let m=line.match(/^\s*namespace\s+(\S+)\s*$/);
  if(m){stack.push({before:ns,kind:"namespace",name:m[1]});ns=ns?ns+"."+m[1]:m[1];continue;}
  m=line.match(/^\s*section(?:\s+(\S+))?\s*$/);
  if(m){stack.push({before:ns,kind:"section",name:m[1]||""});continue;}
  m=line.match(/^\s*end(?:\s+(\S+))?\s*$/);
  if(m){const x=stack.pop();if(!x)throw Error("Unmatched end "+module+" line"+(i+1));ns=x.before;continue;}
  m=line.match(/^\s*(?:@\[[^\n]*\]\s*)?(?:(private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/);
  if(m)decls.push({name:(ns?ns+".":"")+m[2],private:m[1]==="private",line:i+1});
  m=line.match(/^\s*#print\s+axioms\s+(\S+)\s*$/);
  if(m)printRows.push({literal:m[1],namespace:ns,line:i+1});
 }
 if(stack.length)throw Error("Unclosed namespace "+module);
 const by=new Map(decls.map(x=>[x.name,x]));
 const audits=printRows.map(x=>{
  const scopes=[];let s=x.namespace;
  while(s){scopes.push(s+"."+x.literal);s=s.includes(".")?s.slice(0,s.lastIndexOf(".")):"";}
  scopes.push(x.literal.replace(/^_root_\./,""));
  const name=scopes.find(s=>by.has(s))||scopes[0];
  const row=by.get(name)||{private:false};return row.private?"_private."+module+".0."+name:name;
 });
 const forbidden=[...masked.matchAll(/\b(?:sorry|admit|native_decide|sorryAx)\b/g)].map(x=>({token:x[0],offset:x.index}));
 const customAxioms=[...masked.matchAll(/^\s*(?:(?:private|protected)\s+)?axiom\b/gm)].map(x=>x.index);
 return {module,imports:[...masked.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),options:[...raw.matchAll(/^set_option[^\n]+/gm)].map(m=>m[0]),audits,literal_ordered_audits:printRows.map(x=>"#print axioms "+x.literal),audit_name_resolutions:printRows.map((x,i)=>({...x,expected:audits[i]})),forbidden,customAxioms,named_declarations:decls};
}
