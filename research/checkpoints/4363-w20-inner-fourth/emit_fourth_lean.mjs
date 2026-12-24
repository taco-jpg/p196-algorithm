import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const g=JSON.parse(read("fourth-graph.json"));
const phases=ss=>"["+"\n"+ss.map(r=>"  ["+r.join(",")+"]").join(",\n")+"\n"+"]";
const source=read("FourthFinite.template.lean.txt").replace("__FOURTH_STAGES__","["+g.stages.map(phases).join(",\n")+"]").replace("__FOURTH_PROJECTED__",phases(g.finalPairs)).replace("__FOURTH_REMOVED__",phases(g.removedPairs));
fs.writeFileSync(new URL("FourthFinite.lean",import.meta.url),source);
