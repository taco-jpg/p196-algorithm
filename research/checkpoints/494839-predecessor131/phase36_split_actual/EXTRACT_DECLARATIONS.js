function exactLeanDeclarations(text,pinFn){
 let clean="",depth=0,line=false,string=false,escaped=false;
 for(let i=0;i<text.length;i++){const ch=text[i],nx=text[i+1];if(line){clean+=ch==="\n"?"\n":" ";if(ch==="\n")line=false;continue;}if(depth){if(ch==="/"&&nx==="-"){clean+="  ";depth++;i++;continue;}if(ch==="-"&&nx==="/"){clean+="  ";depth--;i++;continue;}clean+=ch==="\n"?"\n":" ";continue;}if(string){clean+=ch;if(escaped)escaped=false;else if(ch==="\\")escaped=true;else if(ch==='"')string=false;continue;}if(ch==='"'){string=true;clean+=ch;continue;}if(ch==="/"&&nx==="-"){depth=1;clean+="  ";i++;continue;}if(ch==="-"&&nx==="-"){line=true;clean+="  ";i++;continue;}clean+=ch;}
 const boundaries=[...clean.matchAll(/^(?:(private )?(theorem|def) ([A-Za-z0-9_]+)|#print|end )/gm)];
 const out=[];for(let i=0;i<boundaries.length;i++){const m=boundaries[i];if(!m[2])continue;const start=m.index,end=(boundaries[i+1]?.index??text.length),length=clean.slice(start,end).trimEnd().length,full=text.slice(start,start+length);const split=m[2]==="theorem"?full.search(/:=\s*by\b/):full.indexOf(":=");if(split<0)throw Error("Missing declaration body "+m[3]);const type=full.slice(0,split),body=full.slice(split);out.push({name:m[3],kind:m[2],visibility:m[1]?"private":"public",complete:pinFn(full),type:pinFn(type),body:pinFn(body),full_type:type,full_body:body});}
 return out;
}
