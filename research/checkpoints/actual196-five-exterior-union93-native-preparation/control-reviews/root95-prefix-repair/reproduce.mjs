import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const makeDigests=new Function(read("streaming_digests.js")+";return makeStreamingDigests;")();
const H=new Function("D",read("hash_text.js")+";return hashText;")(makeDigests());
const locations=JSON.parse(read("INPUT_LOCATIONS.json"));
const evidence=JSON.parse(read(locations.actual_git_evidence));
const input={};for(const key of locations.git_evidence_fields)input[key]=evidence[key];
for(const item of locations.files){
  const source=execFileSync("git",["show",item.commit+":"+item.path],{encoding:"utf8",maxBuffer:8*1024*1024});
  const pin=H(source);
  if(JSON.stringify(pin)!==JSON.stringify(item.pin))throw Error("Input binding mismatch: "+item.field);
  input[item.field]=item.json?JSON.parse(source):source;
}
const review=new Function(read("check_prefix_repair.js")+";return reviewFivePrefixRepair;")();
const result=review(input,H),expected=JSON.parse(read("REVIEW_RESULT.json"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Reproduced review differs");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed})+"\n");
if(result.checks_failed)process.exitCode=1;
