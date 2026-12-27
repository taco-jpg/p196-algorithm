import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const root=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(read("EVIDENCE_UTILITIES.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("EVIDENCE_UTILITIES.js")+";return hashText;")(D);
const refs=JSON.parse(read("ROOT_INPUT_BINDINGS.json"));
function get(r){const body=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:8*1024*1024});const p=H(body);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==r[k])throw Error("Input identity "+r.path);return body;}
const input={files:Object.fromEntries(Object.entries(refs.files).map(([k,r])=>[k,get(r)])),targets:Object.fromEntries(Object.entries(refs.targets).map(([m,rs])=>[m,Object.fromEntries(Object.entries(rs).map(([k,r])=>[k,get(r)]))])),received174:get(refs.received174),api:JSON.parse(read(refs.api_file))};
const result=Function(read("check_root_control.js")+";return checkRootRuntime;")()(input,H);
if(result.checks_failed||JSON.stringify(result)!==JSON.stringify(JSON.parse(read("ROOT_CHECKS.json"))))throw Error("Current root control reproduction failed");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
