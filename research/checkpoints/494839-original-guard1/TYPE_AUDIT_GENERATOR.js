
function topToken(s,token,start=0){
 let depth=0,inString=false,block=0,line=false;
 for(let i=start;i<s.length;i++){
  const c=s[i],n=s[i+1];
  if(line){if(c==="\n")line=false;continue;}
  if(block){if(c==="/"&&n==="-"){block++;i++;}else if(c==="-"&&n==="/"){block--;i++;}continue;}
  if(inString){if(c==="\\")i++;else if(c==='"')inString=false;continue;}
  if(c==="-"&&n==="-"){line=true;i++;continue;}
  if(c==="/"&&n==="-"){block=1;i++;continue;}
  if(c==='"'){inString=true;continue;}
  if(depth===0&&s.startsWith(token,i))return i;
  if("({[".includes(c))depth++;
  else if(")}]".includes(c))depth--;
 }
 return -1;
}
function publicHeaders(raw,module,namespace){
 const matches=[...raw.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:{]+)/gm)];
 const rows=[];
 for(let i=0;i<matches.length;i++){
  const m=matches[i];if(m[1]==="private")continue;
  const chunk=raw.slice(m.index,i+1<matches.length?matches[i+1].index:raw.length);
  const split=topToken(chunk,":=");
  if(split<0)throw Error("No explicit declaration delimiter "+module+" "+m[3]);
  const type=chunk.slice(0,split).trimEnd();
  rows.push({module,name:namespace+"."+m[3],kind:m[2],full_type:type,source_start_utf16:m.index});
 }
 return rows;
}
function exampleType(row){
 const tail=row.full_type.replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|structure)\s+[^\s(:{]+\s*/,"");
 const colon=topToken(tail,":");
 if(colon<0)throw Error("No outer result type "+row.name);
 const binders=tail.slice(0,colon).trim(),result=tail.slice(colon+1).trim();
 return "example : "+(binders?"∀ "+binders+",\n    ":"")+result+" := @"+row.name+"\n";
}
function driver(imports,groups,audits,extra=""){
 let text=imports.map(x=>"import "+x).join("\n")+"\n\n"+
  "set_option autoImplicit false\nset_option Elab.async false\n"+
  "set_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
 for(const group of groups){
  text+="namespace "+group.namespace+"\n";
  if(group.opens)text+=group.opens.map(x=>"open "+x).join("\n")+"\n";
  text+="\n"+group.rows.map(exampleType).join("\n")+"\nend "+group.namespace+"\n\n";
 }
 text+=extra;
 text+=audits.map(x=>"#print axioms "+x).join("\n")+"\n";
 return text;
}

function exactPublicHeaders(raw,module,namespace){
 const re=/^(?:@\[[^\n]*\]\s*)?(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:{]+)/gm;
 const matches=[...raw.matchAll(re)], rows=[];
 for(let i=0;i<matches.length;i++){
  const m=matches[i];if(m[1]==="private")continue;
  const chunk=raw.slice(m.index,i+1<matches.length?matches[i+1].index:raw.length);
  const choices=[{kind:"assignment",pos:topToken(chunk,":=")},{kind:"where",pos:topToken(chunk," where")},{kind:"equations",pos:topToken(chunk,"\n  |")}].filter(x=>x.pos>=0).sort((a,b)=>a.pos-b.pos);
  if(!choices.length)throw Error("Missing exact delimiter "+module+"."+m[3]);
  const type=chunk.slice(0,choices[0].pos).trimEnd().replace(/^@\[[^\n]*\]\s*/,"");
  const row={module,name:namespace+"."+m[3],kind:m[2],full_type:type,source_start_utf16:m.index,delimiter:choices[0].kind};
  if(m[2]==="abbrev"&&m[3]==="Word"&&module==="P196.OriginalArithmeticGuard.Numeric")row.explicit_type_audit_override="example : Type := @P196.OriginalArithmeticGuard.Word\n";
  rows.push(row);
 }
 return rows;
}
function exactExample(row){return row.explicit_type_audit_override||exampleType(row);}
function exactDriver(imports,namespace,opens,rows,audits){
 return imports.map(x=>"import "+x).join("\n")+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\nnamespace "+namespace+"\n"+opens.map(x=>"open "+x).join("\n")+"\n\n"+rows.map(exactExample).join("\n")+"\nend "+namespace+"\n\n"+audits.map(x=>"#print axioms "+x).join("\n")+"\n";
}
