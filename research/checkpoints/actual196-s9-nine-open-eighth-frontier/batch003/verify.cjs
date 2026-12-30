"use strict";
const {H}=require("./hash.cjs");
const {decodeWord}=require("./resume.cjs");
const verify=function verify(files,H,decodeWord){
 const checks=[],ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const m=JSON.parse(files["MANIFEST.json"]),s=JSON.parse(files["FRONTIER_HEADER.json"]);
 for(const key of ["nodes","new_rows"]){for(const part of m.snapshot.parts[key])ok("part "+part.path,H(files[part.path]).git_blob===part.git_blob);s[key]=m.snapshot.parts[key].flatMap(part=>JSON.parse(files[part.path]));}
 ok("complete snapshot",H(JSON.stringify(s)).git_blob===m.snapshot.git_blob);
 ok("unique eight nodes",new Set(s.nodes.map(n=>n[0])).size===s.nodes.length);
 ok("no seven inverse regeneration",s.seven_inverse_regenerations===0);
 ok("queue bounds",s.cursor<=s.queue.length&&s.queue.every(i=>i>=0&&i<s.nodes.length));
 ok("unique row owners",new Set(s.new_rows.map(r=>r[0])).size===s.new_rows.length);
 const fixed=n=>Array.from({length:8},(_,i)=>Math.floor(n/(19**(7-i)))%19);
 ok("fixed decoding agrees",s.nodes.every(n=>JSON.stringify(fixed(n[0]))===JSON.stringify(decodeWord(n[0]))));
 ok("decoder exact",H(files["OriginalEightPackedReplay.lean.txt"]).git_blob===m.new_lean_rows.decoder_source.git_blob);
 ok("audit exact",H(files["PackedReplayImportedAudit.lean.txt"]).git_blob===m.new_lean_rows.decoder_audit.git_blob);
 let total=0;
 for(const ch of m.new_lean_rows.chunks){
  const c=files[ch.path];ok("chunk identity "+ch.path,H(c).git_blob===ch.git_blob);
  const got=[...c.matchAll(/^    \((\d+), (\[[^\n]*\])\)/gm)];ok("chunk count "+ch.path,got.length===ch.count);
  for(let k=0;k<got.length;k++){const r=s.new_rows[ch.first_row+k],codes=[...r[1],...r[2]].map(i=>s.nodes[i][0]);if(Number(got[k][1])!==s.nodes[r[0]][0]||got[k][2]!==JSON.stringify(codes))throw Error("literal packed row "+(ch.first_row+k));}
  total+=got.length;
 }
 ok("all fresh rows",total===m.new_lean_rows.count);
 return{status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,passed:checks.length,failed:0,new_lean_rows:total,nodes:s.nodes.length,cursor:s.cursor,details:checks};
};
module.exports={verify};
if(require.main===module){const fs=require("fs"),path=require("path"),base=__dirname;const m=JSON.parse(fs.readFileSync(path.join(base,"MANIFEST.json"),"utf8"));const names=["MANIFEST.json","FRONTIER_HEADER.json","OriginalEightPackedReplay.lean.txt","PackedReplayImportedAudit.lean.txt",...m.snapshot.parts.nodes.map(p=>p.path),...m.snapshot.parts.new_rows.map(p=>p.path),...m.new_lean_rows.chunks.map(c=>c.path)];const files=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(base,n),"utf8")]));process.stdout.write(JSON.stringify(verify(files,H,decodeWord),null,2)+"\n");}
