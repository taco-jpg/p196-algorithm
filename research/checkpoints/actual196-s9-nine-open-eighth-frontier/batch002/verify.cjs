"use strict";
const {H}=require("./hash.cjs");
const {decodeWord}=require("./resume.cjs");
const verify=function verify(files,H,decodeWord){
 const checks=[],check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const m=JSON.parse(files["MANIFEST.json"]),header=JSON.parse(files["FRONTIER_HEADER.json"]);
 for(const part of m.snapshot.parts)check("part "+part.path,H(files[part.path]).git_blob===part.git_blob);
 header.nodes=m.snapshot.parts.flatMap(part=>JSON.parse(files[part.path]));
 check("full snapshot",H(JSON.stringify(header)).git_blob===m.snapshot.git_blob);
 check("no seven inverse regeneration",header.seven_inverse_regenerations===0);
 check("unique eight codes",new Set(header.nodes.map(n=>n[0])).size===header.nodes.length);
 check("all eight words",header.nodes.every(n=>{const w=decodeWord(n[0]);return w.length===8&&w.every(a=>a>=0&&a<=18);}));
 check("queue bounds",header.cursor<=header.queue.length&&header.queue.every(i=>i>=0&&i<header.nodes.length));
 check("unique queue",new Set(header.queue).size===header.queue.length);
 check("unique original rows",new Set(header.new_rows.map(r=>r[0])).size===header.new_rows.length);
 check("all original row edges",header.new_rows.every(r=>[...r[1],...r[2]].every(i=>i>=0&&i<header.nodes.length)));
 check("reclassifications",header.terminal_classifications.length===m.terminal_overlay.initial_classifications);
 let total=0;
 for(const ch of m.new_lean_rows.chunks){
  const c=files[ch.path];check("chunk identity "+ch.path,H(c).git_blob===ch.git_blob);
  const matches=[...c.matchAll(/theorem row(\d+) : prefixPredecessors (\[[^\n]*\]) =\n    (\[[^\n]*\]) := by decide/g)];
  check("chunk row count "+ch.path,matches.length===ch.count);
  for(let k=0;k<matches.length;k++){
   const j=ch.first_row+k,r=header.new_rows[j],w=decodeWord(header.nodes[r[0]][0]),preds=[...r[1],...r[2]].map(i=>decodeWord(header.nodes[i][0]));
   if(Number(matches[k][1])!==j||matches[k][2]!==JSON.stringify(w)||matches[k][3]!==JSON.stringify(preds))throw Error("literal row "+j);
  }
  total+=matches.length;
 }
 check("all fresh rows represented",total===10000);
 const receipt=JSON.parse(files["ORIGINAL_OUTER_ONE_ACCEPTANCE.json"]);
 check("original accepted receipt",receipt.status==="STANDALONE_ACCEPTED_MODULE"&&receipt.stage_receipts.length===3&&receipt.stage_receipts.every(r=>r.status==="PASS"));
 const ctrl=files["resume.cjs"],original=files["original_resume.cjs"];
 check("inverse implementation literal",ctrl.includes(original.slice(original.indexOf("const inverse"),original.indexOf("function step"))));
 return{status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:0,rows:total,nodes:header.nodes.length,cursor:header.cursor,original_rows:header.new_rows.length,details:checks};
};
module.exports={verify};
if(require.main===module){const fs=require("fs"),path=require("path"),base=__dirname;const m=JSON.parse(fs.readFileSync(path.join(base,"MANIFEST.json"),"utf8"));const names=["MANIFEST.json","FRONTIER_HEADER.json","ORIGINAL_OUTER_ONE_ACCEPTANCE.json","resume.cjs","original_resume.cjs",...m.snapshot.parts.map(p=>p.path),...m.new_lean_rows.chunks.map(c=>c.path)];const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(base,n),"utf8")]));process.stdout.write(JSON.stringify(verify(files,H,decodeWord),null,2)+"\n");}
