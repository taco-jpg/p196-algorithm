// Reproduce 15/16-clock joint synthesis. Node.js; budget failure is not an exclusion.
const fs=require("fs"),path=require("path");
const T=Number(process.argv[2]||15);if(T!==15&&T!==16)throw Error("T must be 15 or 16");
const old=fs.readFileSync(path.join(__dirname,"../affine-inverse-contact-20261231/periodic_head_deeper_ancestor.js"),"utf8");
const w=require(T===15?"./twelve_clock_joint_witness.json":"./fifteen_clock_joint_witness.json");
let s=old.slice(0,old.lastIndexOf("const w=inverseCoverage(data);"));
if(T===16)s=s.replace("const key=i*base.reduce((a,b)=>a*b,1)+s;",'const key=i+":"+s;');
const off=T===15?3:1;
s=s.replace("for(const t of edges(s,qs[i],i===0)){",`const candidates=edges(s,qs[i],i===0).slice();const desired=refOldPorts.map(r=>r.ports[i+1]);const cost=t=>{const a=states(t);return desired.reduce((z,v,j)=>z+Number(v!==undefined&&v!==a[j+${off}]),0);};candidates.sort((a,b)=>cost(a)-cost(b));for(const t of candidates){`);
s=s.replace("const reference=[",`const refOldPorts=oldRows.slice(0,-1).map(physical);const reference=[`);
const run=Function("oldRows",s+"\nreturn inverseCoverage(data);")(w.rows);
const gs=T===15?[0,0,0,1,0,0,0,1,0,0,0,1,0,0,0]:[1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0],j=T===15?3:4;
console.log(JSON.stringify(run(gs,{U:15,H:13,V:15,Z:7},{U:[[j,9]],H:[[j,9]],V:[[j,9]],Z:[[j,9]]},T===15?1600000:1800000),null,2));
