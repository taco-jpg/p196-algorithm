import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const raw={};
for(const f of manifest.files){
 const b=fs.readFileSync(path.join(root,f.path));
 const s=crypto.createHash("sha256").update(b).digest("hex");
 const g=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
 if(b.length!==f.bytes||s!==f.sha256||g!==f.git_blob)throw new Error("Pin mismatch: "+f.path);
 raw[f.path]=b.toString("utf8");
}
const build=new Function("input",raw["build_packet.js"]);
const b1=build(raw["BUILD_INPUTS.json"]),b2=build(raw["BUILD_INPUTS.json"]);
if(b1!==b2)throw new Error("Complete build mismatch");
const b=JSON.parse(b1);
for(const [key,file] of Object.entries({
 core_source:"core/GrowingMatchedNextZeroNineRay.lean.txt",
 core_audit:"core/ImportedAudit.lean.txt",
 consumer_source:"consumer/SevenFourMatchedTwoExclusion.lean.txt",
 consumer_audit:"consumer/ImportedAudit.lean.txt",
 metadata:"SOURCE_METADATA.json"
}))if(b[key]!==raw[file])throw new Error("Artifact reproduction mismatch: "+file);
const check=new Function("input",raw["author_check.js"]);
const a=check(raw["AUTHOR_INPUTS.json"]),c=check(raw["AUTHOR_INPUTS.json"]);
if(a!==c||a!==raw["AUTHOR_REPORT.json"])throw new Error("Whole author report mismatch");
process.stdout.write(a);
