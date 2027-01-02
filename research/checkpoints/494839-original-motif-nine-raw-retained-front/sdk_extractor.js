function extractStandardDeclaration(w,qualifiedName,localName,usage,H){
 const raw=w.full_source_utf8,mask=H.maskLean(raw),esc=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
 const pre="^(?:(?:@\\[[^\\]]*\\])[ \\t]*(?:\\r?\\n[ \\t]*)?)*(?:(?:private|noncomputable|protected|unsafe|partial)\\s+)*";
 const kinds="(?:class inductive|inductive|class|structure|theorem|def|abbrev|opaque|instance)";
 const re=new RegExp(pre+"("+kinds+")\\s+"+esc(localName)+"(?=[\\s:({])","m"),m=re.exec(mask);
 if(!m)throw Error("SDK declaration absent: "+qualifiedName);
 const start=m.index,next=new RegExp(pre+kinds+"\\b|^namespace\\b|^end(?:\\s|$)|^open\\b|^set_option\\b|^attribute\\b|^export\\b|^infix\\b|^notation\\b|^syntax\\b|^macro_rules\\b","gm");
 next.lastIndex=start+m[0].length;const n=next.exec(mask);let end=n?n.index:mask.length;
 while(end>start&&/\s/.test(mask[end-1]))end--;
 let depth=0,headEnd=-1;
 for(let i=start;i<end;i++){if("([{".includes(mask[i]))depth++;if(")]}".includes(mask[i]))depth--;
 if(depth===0&&(mask.slice(i,i+2)===":="||/^where\b/.test(mask.slice(i,i+6)))){headEnd=i;break;}
 if(depth===0&&mask[i]==="\n"&&/^[ \t]*\|/.test(mask.slice(i+1))){headEnd=i;break;}
 }
 if(headEnd<0)throw Error("SDK header delimiter absent: "+qualifiedName);
 while(headEnd>start&&/\s/.test(mask[headEnd-1]))headEnd--;
 const full_header=raw.slice(start,headEnd),full_declaration=raw.slice(start,end);
 return{module:w.module,qualified_name:qualifiedName,name:localName,kind:m[1],private:/\bprivate\s/.test(mask.slice(start,start+m[0].length)),source:w.source,official_url:w.official_url,source_start_utf16:start,source_end_utf16:end,source_start_byte:H.utf8(raw.slice(0,start)).length,source_end_byte:H.utf8(raw.slice(0,end)).length,full_header,full_declaration,header_identity:H.textPin(full_header),declaration_identity:H.textPin(full_declaration),usage};
}
