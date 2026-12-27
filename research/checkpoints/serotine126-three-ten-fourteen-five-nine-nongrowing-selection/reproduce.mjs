import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const manifest=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
let whole="";
for(const part of manifest.parts){
 const body=read(part.path);
 if(JSON.stringify(H(body))!==JSON.stringify(part.pin))throw Error("Input part pin: "+part.path);
 whole+=body;
}
if(JSON.stringify(H(whole))!==JSON.stringify(manifest.whole_pin))throw Error("Whole input pin");
const input=JSON.parse(whole);
const result=Function(read("check_source.js")+"\nreturn checkNongrowingSelection;")()(input,H);
if(result.checks_failed)throw Error(JSON.stringify(result.checks.filter(x=>!x.pass)));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Author result mismatch");
process.stdout.write(JSON.stringify({
 checks_passed:result.checks_passed,checks_failed:result.checks_failed,
 input_pin:H(whole),source_pin:H(input.files.source.content),audit_pin:H(input.files.audit.content),
 mode:"STATIC_SOURCE_API_CUSTODY_REPRODUCTION_NO_LEAN_ORIGINAL_OR_NATIVE"
},null,2)+"\n");
