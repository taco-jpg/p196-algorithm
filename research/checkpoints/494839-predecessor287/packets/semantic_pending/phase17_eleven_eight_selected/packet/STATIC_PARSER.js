function parseSource(s,module,path,wanted,pin){
 const ns=/^namespace (\S+)/m.exec(s)?.[1];if(!ns)throw Error("namespace "+module);
 const starts=[...s.matchAll(/^((?:(?:private|noncomputable|protected) )*)(theorem|def|abbrev|structure|instance)\b([^\n]*)/gm)];
 let anon=0;const result=[];
 for(let i=0;i<starts.length;i++){
  const x=starts[i],kind=x[2],name=kind==="instance"?"@source_instance_"+(++anon):/^\s+([A-Za-z0-9_]+)/.exec(x[3])?.[1];
  if(wanted&&!wanted.includes(name))continue;
  let full=s.slice(x.index,starts[i+1]?.index??s.length);
  const stop=/^(?:#print axioms|end\b|\/--|\/-!)/m.exec(full);if(stop)full=full.slice(0,stop.index);
  const opt=full.indexOf("\nset_option ");if(opt>=0)full=full.slice(0,opt);full=full.trimEnd();
  const sep=(kind==="structure"?/ where\n/:/\s+:=/).exec(full);if(!sep)throw Error("separator "+name);
  const type=full.slice(0,sep.index),body=full.slice(sep.index+sep[0].length);
  const r={module,name,qualified_name:kind==="instance"?null:ns+"."+name,source_scoped_id:module+":"+name,kind,visibility:x[1].includes("private")?"private":"public",source_file:path,source:pin(s),span:{char_start:x.index,char_end:x.index+full.length,byte_start:pin(s.slice(0,x.index)).bytes,byte_end:pin(s.slice(0,x.index+full.length)).bytes},full,type,separator:sep[0],body};
  for(const f of ["full","type","body"])r[f+"_pin"]=pin(r[f]);result.push(r);
 }
 if(wanted&&wanted.some(n=>!result.some(r=>r.name===n)))throw Error("missing "+module+" "+wanted.filter(n=>!result.some(r=>r.name===n)));
 return result;
}
