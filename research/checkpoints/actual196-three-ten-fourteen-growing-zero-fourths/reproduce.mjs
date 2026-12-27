import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const b=JSON.parse(read("INPUT_BINDINGS.json")),input={};
for(const [key,row]of Object.entries(b.files)){
 const body=execFileSync("git",["show",row.commit+":"+row.path],{encoding:"utf8",maxBuffer:4*1024*1024});
 const actual=H(body);for(const k of ["bytes","sha256","git_blob"])if(actual[k]!==row.pin[k])throw Error("Input pin: "+key);
 input[key]=body;
}
input.module=b.module;input.public_name=b.public_name;
input.pins=Object.fromEntries(Object.entries(b.files).map(([k,v])=>[k,v.pin]));
input.extension=JSON.parse(read("TYPE_EXTENSION.json"));
input.foundation_apis=b.foundation_apis;
const result=Function(read("check_source.js")+"\nreturn checkSource;")()(input,H);
if(result.checks_failed)throw Error(JSON.stringify(result.checks.filter(x=>!x.pass)));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Saved result differs");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
