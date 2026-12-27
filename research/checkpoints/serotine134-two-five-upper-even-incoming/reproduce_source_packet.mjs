import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {dirname,join} from "node:path";
const root=dirname(fileURLToPath(import.meta.url)),read=p=>readFileSync(join(root,p),"utf8");
const D=Function(read("DIGESTS.js")+";return makeStreamingDigests();")();
const H=Function("D",read("HASH_TEXT.js")+";return hashText;")(D);
const P=Function(read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const check=Function(read("verify_source_packet.js")+";return checkTwoFiveUpperEven;")();
const result=check(JSON.parse(read("AUTHOR_INPUTS.json")),H,P);
const expected=JSON.parse(read("AUTHOR_CHECKS.json"));
if(JSON.stringify(result)!==JSON.stringify(expected)) throw new Error("Static report reproduction differs.");
if(result.checks_failed!==0) throw new Error("Static source packet check failed.");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
// This reproduces text/source checks only. It never executes saved new scalar diagnostics or Lean.
