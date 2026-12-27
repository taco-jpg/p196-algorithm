import {readFileSync} from "node:fs";
const here=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const D=Function(here("streaming_digests.js")+";return makeStreamingDigests();")();
const H=Function("D",here("hash_text.js")+";return hashText;")(D);
const text=here("REPAIR_INPUTS.json"),manifest=JSON.parse(here("INPUT_MANIFEST.json"));
if(!["bytes","sha256","git_blob"].every(k=>H(text)[k]===manifest[k]))throw Error("Complete input pin");
const result=Function(here("check_repair.js")+";return checkCarryBitRepair;")()(JSON.parse(text),H);
if(result.checks_failed||JSON.stringify(result)!==here("AUTHOR_CHECKS.json").trim())throw Error("Author checks mismatch");
console.log(JSON.stringify({schema:"p196-carry-bit-repair-author-reproduction-v1",checks_passed:result.checks_passed,checks_failed:result.checks_failed,native_acceptance:false,lean_processes:0,original_requests:0,scalar_census:false}));
