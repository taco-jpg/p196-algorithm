"use strict";
function declarations(source){
 const starts=[...source.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)];
 return starts.map((m,i)=>{
  const end=starts[i+1]?.index??source.indexOf("\nend ",m.index);
  const cut=end<0?source.length:end,assign=source.indexOf(":=",m.index);
  if(assign<0||assign>=cut)throw new Error("Missing declaration assignment "+m[3]);
  return {name:m[3],private:!!m[1],kind:m[2],start:m.index,end:cut,assign,header:source.slice(m.index,assign),raw_type:source.slice(m.index+m[0].length,assign),body:source.slice(assign+2,cut),text:source.slice(m.index,cut)};
 });
}
function auditExamples(audit){
 const starts=[...audit.matchAll(/^example\b/gm)];
 return starts.map((m,i)=>{const eq=audit.indexOf(":=",m.index),end=starts[i+1]?.index??audit.length;return{raw:audit.slice(m.index+m[0].length,eq),body:audit.slice(eq+2,end)};});
}
module.exports={declarations,auditExamples};
