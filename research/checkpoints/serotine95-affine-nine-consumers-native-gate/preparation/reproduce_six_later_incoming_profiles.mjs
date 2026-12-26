import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"..");
const read=name=>{
 const target=path.resolve(root,name);
 if(!target.startsWith(root+path.sep))throw Error("Path outside this saved preparation");
 return fs.readFileSync(target,"utf8");
};
const reproduce=new Function(read("preparation/reproduce_six_later_incoming_profiles.js")+"\nreturn reproduceSixLaterIncoming;")();
const result=reproduce(read);
const saved=JSON.parse(read("preparation/REPRODUCTION.json"));
if(JSON.stringify(result)!==JSON.stringify(saved))throw Error("Saved reproduction differs");
const make=new Function(read("preparation/streaming_digests.js")+"\nreturn makeStreamingDigests;")();
const H=new Function("D",read("preparation/hash_text.js")+"\nreturn hashText;")(make());
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
for(const entry of manifest.files){
 const p=H(read(entry.path));
 if(!["bytes","sha256","git_blob"].every(k=>p[k]===entry[k]))throw Error("Packaged file pin "+entry.path);
}
console.log(JSON.stringify(result,null,2));
