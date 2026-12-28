import fs from "node:fs/promises";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const dir=path.dirname(fileURLToPath(import.meta.url)),req=createRequire(import.meta.url);
const {H}=req("./hash_runtime.cjs"),{checkControl}=req("./check_control.cjs"),{checkReport}=req("./check_report.cjs");
const E=JSON.parse(await fs.readFile(path.join(dir,"INPUT_REFERENCES.json"),"utf8")),V=JSON.parse(await fs.readFile(path.join(dir,"EVIDENCE.json"),"utf8")),T={};
for(const r of E){const res=await fetch("https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+r.commit+"/"+r.path);if(!res.ok)throw Error("HTTP "+res.status+" for "+r.id);T[r.id]=await res.text();}
const memo=new Map(),pin=t=>{if(!memo.has(t))memo.set(t,H(t));return memo.get(t);};
const source=checkControl(T,E,V,pin),report=checkReport(JSON.parse(await fs.readFile(path.join(dir,"CONTROL_REVIEW.json"),"utf8")),JSON.parse(T.contract));
process.stdout.write(JSON.stringify({source,report},null,2)+"\n");if(source.checks_failed||report.checks_failed)process.exitCode=1;
