// Pure backward intersection of immutable saved edge matrices and saved endpoint results.
// No orbit, inverse-prefix, or forward-prefix query is performed.
import fs from "node:fs";
const [portsPath, intersectionsPath, supportPath, outputPath] = process.argv.slice(2);
if (!outputPath) throw new Error("usage: node backward_join.mjs ports.json intersections.json support.json output.json");
const packed=JSON.parse(fs.readFileSync(portsPath,"utf8"));
const raw=JSON.parse(fs.readFileSync(intersectionsPath,"utf8"));
const rows=Array.isArray(raw)?raw:raw.histories;
const support=JSON.parse(fs.readFileSync(supportPath,"utf8"));
const supportRows=Array.isArray(support)?support:support.histories;
const edges=new Map(packed.edges.map(e=>[e.key,e.ports]));
const old=new Map(supportRows.map(r=>[r.id,r.starts]));
const results=rows.map(r=>{
  const history=r.history;
  let current=new Set(r.compatible_terminal_pairs.map(([a,b])=>19*a+b));
  const stages=Array(history.length);stages[history.length-1]={index:history.length-1,codes:[...current].sort((a,b)=>a-b)};
  for(let i=history.length-2;i>=0;i--){
    const key=history[i].join(",")+"->"+history[i+1].join(",");
    const ports=edges.get(key);if(!ports)throw new Error("missing saved edge "+key);
    current=new Set(ports.filter(p=>current.has(p[1])).map(p=>p[0]));
    stages[i]={index:i,codes:[...current].sort((a,b)=>a-b)};
  }
  const original=old.get(r.id);if(!original)throw new Error("missing original support "+r.id);
  const allowed=new Set(original);for(const a of current)if(!allowed.has(a))throw new Error("support expanded");
  return{id:r.id,history,initial_codes:[...current].sort((a,b)=>a-b),stages,original_initial_count:original.length};
});
fs.writeFileSync(outputPath,JSON.stringify(results,null,2)+"\n");
