function parseSimpleLean(source,module,H){
 const re=/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_]+)/gm,starts=[...source.matchAll(re)],out=[];
 for(let i=0;i<starts.length;i++){
  const m=starts[i],start=m.index;let stop=i+1<starts.length?starts[i+1].index:source.indexOf("\n#print axioms",start);
  if(stop<0)throw Error("Missing end boundary");
  let whole=source.slice(start,stop);const doc=whole.indexOf("\n/--");if(doc>=0)whole=whole.slice(0,doc);
  whole=whole.trimEnd();const end=start+whole.length;let eq=whole.indexOf(":=");if(eq<0)eq=whole.indexOf("\n  |");
  if(eq<0)throw Error("No declaration body "+m[3]);
  const header=whole.slice(0,eq).trimEnd(),prefix=m[0],rest=header.slice(prefix.length).trimStart();
  let depth=0,cut=-1;
  for(let j=0;j<rest.length;j++){const c=rest[j];if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===":"&&depth===0){cut=j;break;}}
  if(cut<0)throw Error("No result type "+m[3]);
  const binders=rest.slice(0,cut).trim(),type=rest.slice(cut+1).trim();
  const args=[];let j=0;
  while(j<binders.length){if(/\s/.test(binders[j])){j++;continue;}const open=binders[j],close={"(":")","{":"}","[":"]"}[open];if(!close)throw Error("Binder syntax "+m[3]);let n=1,k=j+1;while(k<binders.length&&n){if(binders[k]===open)n++;if(binders[k]===close)n--;k++;}if(n)throw Error("Binder end");const group=binders.slice(j+1,k-1);if(open==="("){const p=group.indexOf(":");if(p<0)throw Error("Binder type");args.push(...group.slice(0,p).trim().split(/\s+/));}j=k;}
  out.push({module,source:H.textPin(source),kind:m[2],name:m[3],qualified_name:module+"."+m[3],visibility:m[1]?"private":"public",source_start_utf16:start,source_end_utf16:end,full_header:header,binders,return_type:type,full_type:binders?"∀ "+binders+",\n  "+type:type,full_declaration:whole,header_identity:H.textPin(header),declaration_identity:H.textPin(whole),explicit_arguments:args});
 }
 return out;
}
