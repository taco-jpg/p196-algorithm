import fs from "node:fs";
import crypto from "node:crypto";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const manifest=JSON.parse(read("REPRODUCTION.json"));
const sha=(alg,s)=>crypto.createHash(alg).update(s).digest("hex");
for(const f of manifest.files){
 const raw=read(f.path),bytes=Buffer.byteLength(raw);
 if(bytes!==f.bytes||sha("sha256",raw)!==f.sha256||sha("sha1",Buffer.concat([Buffer.from("blob "+bytes+"\0"),Buffer.from(raw)]))!==f.git_blob)throw Error("artifact identity: "+f.path);
}
const built=new Function("input",read("BUILDER.js"))(JSON.parse(read("BUILD_INPUT.json")));
if(built.source!==read("GrowingNineMaximumOutputObstruction.lean")||built.audit!==read("GrowingNineMaximumOutputObstructionAudit.lean")||JSON.stringify(built.metadata,null,2)+"\n"!==read("ENDPOINT.json"))throw Error("complete build mismatch");
const report=new Function("input",read("AUTHOR_CHECKER.js"))(JSON.parse(read("AUTHOR_INPUT.json")));
if(JSON.stringify(report,null,2)+"\n"!==read("AUTHOR_REPORT.json"))throw Error("complete report mismatch");
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,findings:report.finding_count,native:0})+"\n");
