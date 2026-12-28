"use strict";
// Read-only source-header and audit-statement parser; no Lean execution.
module.exports = (function(){
 const token=s=>s.match(/[\p{L}_][\p{L}\p{N}_']*|\d+|:=|=>|->|[^\s]/gu)||[];
 const idCount=(s,n)=>token(s).filter(x=>x===n).length;
 function declarations(source){
  const re=/^(?:@\[[^\n]*\]\s*)?(?:(private|protected)\s+)?(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b/gm,out=[];let m;
  while((m=re.exec(source))){
   const start=m.index+m[0].indexOf(m[2]),assignment=source.indexOf(":=",start);
   const eq=source.slice(start).search(/\n\s*\|/),equations=eq<0?Infinity:start+eq;
   const end=Math.min(assignment<0?Infinity:assignment,equations);
   if(!Number.isFinite(end))throw Error("unterminated declaration "+m[3]);
   const header=source.slice(start,end).trim(),after=header.replace(new RegExp("^"+m[2]+"\\s+"+m[3]+"\\b"),"").trim();
   let depth=0,colon=-1;
   for(let i=0;i<after.length;i++){const ch=after[i];if("({[".includes(ch))depth++;else if(")}]".includes(ch))depth--;else if(ch===":"&&depth===0){colon=i;break;}}
   if(colon<0)throw Error("no declaration type "+m[3]);
   const parameters=after.slice(0,colon).trim(),result=after.slice(colon+1).trim(),type=parameters?"∀ "+parameters+", "+result:result;
   out.push({name:m[3],visibility:m[1]||"public",kind:m[2],line:source.slice(0,start).split("\n").length,header,raw_header:source.slice(m.index,end).trim(),type,parameters,result});
  }
  return out;
 }
 function assertions(source){
  const re=/^#check \((\S+)\s*:\s*/gm;let m;const out=[];
  while((m=re.exec(source))){const start=m.index,open=source.indexOf("(",start);let depth=0,end=-1;
   for(let i=open;i<source.length;i++){if(source[i]==="(")depth++;else if(source[i]===")"&&--depth===0){end=i;break;}}
   if(end<0)throw Error("unclosed audit "+m[1]);
   out.push({name:m[1],type:source.slice(m.index+m[0].length,end).trim(),statement:source.slice(start,end+1),line:source.slice(0,start).split("\n").length});
  }
  return out;
 }
 return{token,idCount,declarations,assertions};
})();
