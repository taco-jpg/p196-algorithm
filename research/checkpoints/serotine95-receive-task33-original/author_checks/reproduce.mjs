import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),directory=process.argv[2];
if(!directory)throw Error("Usage: node reproduce.mjs <directory-of-reference-texts>");
const names=["hash_runtime.js","check_source.js","INPUT_REFERENCES.json","CHECK_RESULTS.json","run_returned_runner.js"];
const packet=Object.fromEntries(names.map(name=>[name,fs.readFileSync(path.join(here,name),"utf8")]));
const input=JSON.parse(packet["INPUT_REFERENCES.json"]),bodies={};
for(const r of input.references){
 if(!/^ref[0-9]{3}$/.test(r.id))throw Error("Invalid reference ID");
 bodies[r.id]=fs.readFileSync(path.join(directory,r.id+".txt"),"utf8");
}
const module={exports:{}};Function("module","exports",packet["run_returned_runner.js"])(module,module.exports);
process.stdout.write(JSON.stringify(module.exports.runReturnedTask33Receiver(packet,bodies),null,2)+"\n");
