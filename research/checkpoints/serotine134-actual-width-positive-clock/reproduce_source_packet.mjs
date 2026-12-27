import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {dirname,join} from "node:path";
const root=dirname(fileURLToPath(import.meta.url)),read=p=>readFileSync(join(root,p),"utf8");
const D=Function(read("DIGESTS.js")+";return makeStreamingDigests();")();
const H=Function("D",read("HASH_TEXT.js")+";return hashText;")(D);
const P=Function(read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const check=Function(read("verify_source_packet.js")+";return checkWidthClockAndSelection;")();
const result=check(JSON.parse(read("AUTHOR_INPUTS.json")),H,P);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw new Error("Static reproduction differs.");
if(result.checks_failed)throw new Error("Static check failure.");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
// Pure returned-text and source-binding checks only; no Lean, scalar diagnostic, native or original operation.
