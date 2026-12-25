// Select already-saved rows only; no prefix/orbit evaluation.
import fs from "node:fs";
const [aPath,bPath,outPath]=process.argv.slice(2);
if(!outPath)throw Error("usage: node select_two_cases.mjs case_2.json case_3.json output.json");
const select=(filename,a,b)=>{const f=JSON.parse(fs.readFileSync(filename,"utf8"));return f.candidates.filter(r=>r.current[6]===a&&r.current[7]===b);};
fs.writeFileSync(outPath,JSON.stringify({A:select(aPath,13,6),B:select(bPath,6,4)},null,2)+"\n");
