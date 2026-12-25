import fs from "node:fs";
const analysis=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const histories=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
const result=histories.map(history=>{let allowed=[3];const stages=[{index:8,sevenths:allowed}];for(let i=7;i>=0;i--){const key=history[i].join(",")+"->"+history[i+1].join(",");const edge=analysis.edges.find(e=>e.key===key);if(!edge)throw Error("Missing original edge: "+key);allowed=[...new Set(edge.ports.filter(p=>allowed.includes(p.v)).map(p=>p.a))].sort((a,b)=>a-b);stages.unshift({index:i,sevenths:allowed});}return{history,initial_sevenths:allowed,stages};});
process.stdout.write(JSON.stringify(result,null,2)+"\n");
