
function mask(source){
 let out="",depth=0,line=false,quote=false;
 for(let i=0;i<source.length;i++){
  const c=source[i],n=source[i+1];
  if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;continue;}
  if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
  if(quote){out+=c==="\n"?"\n":" ";if(c==="\\"){out+=" ";i++;}else if(c==='"')quote=false;continue;}
  if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
  if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
  if(c==='"'){quote=true;out+=" ";continue;} out+=c;
 }
 return out;
}
function namespaceAt(clean,offset){const stack=[];for(const m of clean.slice(0,offset).matchAll(/^(namespace|section|end)(?:[ \t]+([A-Za-z0-9_.]+))?[ \t]*$/gm)){if(m[1]==="end")stack.pop();else stack.push({kind:m[1],name:m[2]||""});}return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");}
function binders(raw){
 let depth=0,start=-1,end=-1;const args=[],explicit=[],implicit=[];
 for(let i=0;i<raw.length;i++){const c=raw[i];if("([{".includes(c)){if(depth===0)start=i;depth++;}else if(")]}".includes(c)){depth--;if(depth===0){const g=raw.slice(start+1,i),p=g.indexOf(":");if(p>=0){const names=g.slice(0,p).trim().split(/\s+/);args.push(...names);(raw[start]==="("?explicit:implicit).push(...names);}}}else if(c===":"&&depth===0){end=i;break;}}
 return{args,explicit,implicit,parameter_text:raw.slice(0,end).trimEnd(),result:raw.slice(end+1).trim()};
}
function declarations(source){
 const clean=mask(source),out=[],marks=[...clean.matchAll(/^(private )?(theorem|def|inductive|structure|abbrev) ([A-Za-z0-9_.']+)/gm)];
 for(const m of marks){
  const from=m.index+m[0].length;const boundary=/^(?:(?:private )?(?:theorem|def|inductive|structure|abbrev)\s|namespace\s|section(?:\s|$)|end(?:\s|$)|open\s|set_option\s|macro\s|syntax\s|#)/gm;boundary.lastIndex=from;const next=boundary.exec(clean),end=next?next.index:source.length;
  let last=end-1;while(last>=from&&/\s/.test(clean[last]))last--;
  const assignment=clean.indexOf(":=",from),has=assignment>=from&&assignment<=last;
  const part=clean.slice(from,last+1),caseIndex=part.search(/\n[ \t]+\|/),headerEnd=has?assignment:caseIndex<0?last+1:from+caseIndex;
  const owner=namespaceAt(clean,m.index);out.push({name:m[3],owner:(owner?owner+".":"")+m[3],kind:m[2],private:!!m[1],raw_type:source.slice(from,headerEnd).trimEnd(),body:has?source.slice(assignment+2,last+1).trim():source.slice(headerEnd,last+1).trim(),whole_declaration:source.slice(m.index,last+1),start:m.index,end:last+1});
 }
 return out;
}
function auditExamples(source){const starts=[...source.matchAll(/^example\b/gm)].map(m=>m.index),out=[];for(let k=0;k<starts.length;k++){let end=k+1<starts.length?starts[k+1]:source.indexOf("\n#print",starts[k]);if(end<0)end=source.length;const frame=source.slice(starts[k],end).trimEnd(),a=frame.indexOf(":=");out.push({raw_type:frame.slice(7,a).trimEnd(),body:frame.slice(a+2).trim(),whole:frame});}return out;}
module.exports={mask,namespaceAt,binders,declarations,auditExamples};

const originalParser = module.exports;
module.exports = {...originalParser,
 declarations: source => originalParser.declarations(source).map(d=>({...d,visibility:d.private?"private":"public"})),
 binders: raw => { const b=originalParser.binders(raw); return {...b,arguments:b.args}; }
};
