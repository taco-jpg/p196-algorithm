import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const author=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(author),read=n=>fs.readFileSync(path.join(author,n),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const I=JSON.parse(read("BINDING_INPUTS.json"));
const result=Function(read("bind_core.js")+"\nreturn bindNineBinderCore;")()(I,H);
for(const[name,text]of Object.entries(result.files)){if(fs.readFileSync(path.join(root,name),"utf8")!==text)throw Error("Current binding output differs "+name);}
process.stdout.write(JSON.stringify({checks_passed:result.checks.checks_passed,checks_failed:result.checks.checks_failed,source_core:I.core_sha,generated_files:Object.keys(result.files).length,native:0,python:0,original_requests:0,payload_reads:0,ref_actions:0},null,2)+"\n");
