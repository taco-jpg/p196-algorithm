"use strict";
const {generateSources: originalSources}=require("./source_generator.js");
function generateSources(core,rows,actions,mapping) {
 const all=originalSources(core,rows,actions,mapping),old=all["TraceData.lean"];
 const first=old.indexOf("def traceBlock000 :"),end=old.indexOf("def certificate :");
 if(first<0||end<first)throw Error("Missing original source boundaries");
 const body=old.slice(first,end);
 const declarations=[...body.matchAll(/def traceBlock\d{3} : List Std\.Tactic\.BVDecide\.LRAT\.IntAction := \[\n[\s\S]*?\n\]\n\n/g)].map(x=>x[0]);
 if(declarations.length!==87||declarations.join("")!==body)throw Error("Exact original declaration partition failed");
 const groups=[];let group=[],size=0;
 for(const declaration of declarations){
  if(group.length&&size+declaration.length>200000){groups.push(group);group=[];size=0;}
  group.push(declaration);size+=declaration.length;
 }
 if(group.length)groups.push(group);
 const header=old.slice(0,first),footer=old.slice(end),imports=[];
 for(let i=0;i<groups.length;i++){
  const name="Part"+String(i).padStart(3,"0");
  all[name+".lean"]=(i?"import P196.FoldedDFAMonitor.Native22Refutation.TraceParts.Part"+String(i-1).padStart(3,"0")+"\n":"")+header+groups[i].join("")+"end Agent104.DFASafety.Native22Refutation\n";
  imports.push("import P196.FoldedDFAMonitor.Native22Refutation.TraceParts."+name);
 }
 if(groups.length!==22||header+groups.flat().join("")+footer!==old)throw Error("Exact reconstruction failed");
 all["TraceData.lean"]=imports.join("\n")+"\n"+header+footer;
 return all;
}
module.exports={generateSources};
