import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";
const dir=process.argv[2]||".";
const layout=JSON.parse(fs.readFileSync(path.join(dir,"INPUT_LAYOUT.json"),"utf8"));
let input="";
for(const p of layout.parts){const s=fs.readFileSync(path.join(dir,p.name),"utf8");if(Buffer.byteLength(s)!==p.bytes||createHash("sha256").update(s).digest("hex")!==p.sha256)throw Error("Input part mismatch "+p.name);input+=s;}
if(Buffer.byteLength(input)!==layout.whole.bytes||createHash("sha256").update(input).digest("hex")!==layout.whole.sha256)throw Error("Whole input mismatch");
const program=fs.readFileSync(path.join(dir,"CHECK.js"),"utf8");
const actual=JSON.stringify(new Function("input",program)(JSON.parse(input)),null,2)+"\n";
const expected=fs.readFileSync(path.join(dir,"INDEPENDENT_REVIEW.json"),"utf8");
if(actual!==expected)throw Error("Whole report differs");
process.stdout.write(actual);
