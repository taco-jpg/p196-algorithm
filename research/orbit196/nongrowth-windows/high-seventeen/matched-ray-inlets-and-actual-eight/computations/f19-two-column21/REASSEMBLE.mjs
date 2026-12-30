import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
export function exactFile(raw, expected) {
 const bytes=Buffer.byteLength(raw,"utf8");
 const sha256=crypto.createHash("sha256").update(raw,"utf8").digest("hex");
 const git_blob=crypto.createHash("sha1").update("blob "+bytes+"\0").update(raw,"utf8").digest("hex");
 if(bytes!==expected.bytes||sha256!==expected.sha256||git_blob!==(expected.git_blob||expected.computed_git_blob))throw Error("Content mismatch");
 return raw;
}
export function reassemble(manifestPath) {
 const m=JSON.parse(fs.readFileSync(manifestPath,"utf8"));
 const raw=m.parts.map(p=>exactFile(fs.readFileSync(path.join(path.dirname(manifestPath),p.path),"utf8"),p)).join("");
 return exactFile(raw,m.whole);
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 if(!process.argv[2])throw Error("Usage: node REASSEMBLE.mjs RESULT_PARTS.json [output.json]");
 const raw=reassemble(path.resolve(process.argv[2]));
 if(process.argv[3])fs.writeFileSync(process.argv[3],raw);else process.stdout.write(raw);
}
