import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const program=fs.readFileSync(path.join(root,"independent_check.js"),"utf8");
const input=JSON.parse(fs.readFileSync(path.join(root,"INDEPENDENT_INPUT.json"),"utf8"));
const actual=JSON.stringify(new Function("input",program)(input),null,2)+"\n";
const expected=fs.readFileSync(path.join(root,"INDEPENDENT_REVIEW.json"),"utf8");
if(actual!==expected)throw Error("Whole independent report differs");
process.stdout.write(actual);
