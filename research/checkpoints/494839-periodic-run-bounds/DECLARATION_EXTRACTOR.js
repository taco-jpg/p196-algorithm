function extractLeanDeclaration(raw,name){
 const escape=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:@\\[[^\\n]*\\]\\s*)?(?:(?:private|protected|noncomputable|unsafe)\\s+)*(?:theorem|lemma|def|abbrev|structure|inductive)\\s+"+escape(name)+"(?=[\\s(:=])","gm");
 const matches=[...raw.matchAll(re)]; if(matches.length!==1)throw Error("declaration match count "+name+" "+matches.length);
 const start=matches[0].index,after=start+matches[0][0].length;
 const rest=raw.slice(after);
 const boundary=/\n(?=\/[-*]|#|end(?:\s|$)|namespace\s|section(?:\s|$)|variable(?:\s|$)|set_option\s|open\s|(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s)/g;
 const next=boundary.exec(rest);let end=next?after+next.index:raw.length;
 while(end>start&&/\s/.test(raw[end-1]))end--;
 const full=raw.slice(start,end);
 let depth=0,split=-1;for(let i=0;i<full.length-1;i++){const c=full[i];if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(depth===0&&full.slice(i,i+2)===":="){split=i;break;}}
 if(split<0){const eq=full.match(/\n[ \t]+\|/);if(eq)split=eq.index;}
 if(split<0)throw Error("no definition marker "+name);
 const header=full.slice(0,split).trimEnd();
 return {source_start_utf16:start,source_end_utf16:end,full_header:header,full_declaration:full,private:/^private\b/.test(full),kind:full.match(/\b(theorem|lemma|def|abbrev|structure|inductive)\b/)[1]};
}
