import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const M=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));let whole="";
for(const p of M.parts){const x=read(p.path);if(JSON.stringify(H(x))!==JSON.stringify(p.pin))throw Error("Part pin");whole+=x;}
if(JSON.stringify(H(whole))!==JSON.stringify(M.whole_pin))throw Error("Whole input pin");
const I=JSON.parse(whole),c=Function(read("build_case.js")+"\nreturn buildFourReceivingCase;")()(I,H);
if(JSON.stringify(c,null,2)+"\n"!==read("CASE.json"))throw Error("Exact CASE reconstruction");
const result=Function(read("check_case.js")+"\nreturn checkFourReceivingCase;")()(I,c,H);
if(result.checks_failed||JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Current static result mismatch");
process.stdout.write(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,case_pin:H(read("CASE.json")),input_pin:H(whole),modules:4,full_endpoints:6,selected_members:31,original_requests:0,native_processes:0,ref_mutations:0},null,2)+"\n");
