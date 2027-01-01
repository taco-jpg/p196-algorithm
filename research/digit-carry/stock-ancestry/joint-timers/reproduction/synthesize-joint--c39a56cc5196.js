// Reproduce the joint 12-clock witness; pinned parent files in ../affine-inverse-contact-20261231.
const fs=require("fs"),path=require("path");
const prior=path.join(__dirname,"../affine-inverse-contact-20261231");
const source=fs.readFileSync(path.join(prior,"periodic_head_deeper_ancestor.js"),"utf8");
const witness=JSON.parse(fs.readFileSync(path.join(prior,"periodic_head_deeper_ancestor.json"),"utf8"));
let s=source.slice(0,source.lastIndexOf("const w=inverseCoverage(data);"));
s=s.replace("for(const t of edges(s,qs[i],i===0)){",`const candidates=edges(s,qs[i],i===0).slice();const desired=refOldPorts.map(r=>r.ports[i+1]);const cost=t=>{const a=states(t);return desired.reduce((z,v,j)=>z+Number(v!==undefined&&v!==a[j+1]),0);};candidates.sort((a,b)=>cost(a)-cost(b));for(const t of candidates){`);
s=s.replace("const reference=[",`const refOldPorts=oldRows.slice(0,-1).map(physical);const reference=[`);
const run=Function("oldRows",s+"\nreturn inverseCoverage(data);")(witness.rows);
console.log(JSON.stringify(run([1,0,0,0,1,0,0,0,1,0,0,0],{U:15,H:13,V:15,Z:7},{U:[[4,9]],H:[[4,9]],V:[[4,9]],Z:[[4,9]]},2500000),null,2));
