function extractR14Declarations(raw,module,source,P){
 const ns=(raw.match(/^namespace\s+([A-Za-z0-9_.]+)/m)||[])[1];
 if(!ns)throw Error("namespace missing "+module);
 const matches=[...raw.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];
 function delimiter(s,kind){
  let depth=0,block=0,line=false,str=false;
  for(let i=0;i<s.length;i++){
   const a=s[i],b=s[i+1];
   if(line){if(a==="\n")line=false;continue;}
   if(block){if(a==="/"&&b==="-"){block++;i++;}else if(a==="-"&&b==="/"){block--;i++;}continue;}
   if(str){if(a==="\\")i++;else if(a==='"')str=false;continue;}
   if(a==="-"&&b==="-"){line=true;i++;continue;}
   if(a==="/"&&b==="-"){block=1;i++;continue;}
   if(a==='"'){str=true;continue;}
   if("({[".includes(a)){depth++;continue;}
   if(")}]".includes(a)){depth--;continue;}
   if(depth===0&&kind==="structure"&&s.slice(i,i+5)==="where"&&!/[A-Za-z0-9_']/.test(s[i-1]||"")&&!/[A-Za-z0-9_']/.test(s[i+5]||""))return i;
   if(depth===0&&kind!=="structure"&&a===":"&&b==="=")return i;
  }throw Error("outer delimiter missing");
 }
 return matches.map((m,i)=>{
  let end=i+1<matches.length?matches[i+1].index:raw.length;
  let slice=raw.slice(m.index,end);
  const command=slice.search(/^(?:#print axioms|end\s|elab\s|namespace\s)/m);
  if(command>=0)end=m.index+command;
  slice=raw.slice(m.index,end);
  const doc=slice.search(/\n\/--[\s\S]*?-\s*\/\s*$/);
  if(doc>=0)end=m.index+doc;
  const full=raw.slice(m.index,end).trimEnd()+"\n";
  const at=delimiter(full,m[2]);
  return {module,name:m[3],qualified_name:ns+"."+m[3],kind:m[2],visibility:m[1]||"public",
   full_type:full.slice(0,at).trimEnd(),full_declaration:full,source,
   source_start_utf16:m.index,declaration_identity:{...P.textPin(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"}};
 });
}