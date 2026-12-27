import {readFile} from "node:fs/promises";
const read=p=>readFile(new URL(p,import.meta.url),"utf8");
const u=await read("evidence_utilities.js");
const U=Function(u+";return makeEvidenceUtilities;")()();
const G=Function(u+";return defsGitBlob;")();
const P=Function(await read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const pin=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(await read("AUTHOR_INPUTS_MANIFEST.json"));
const parts=[];
for(const p of manifest.parts){const t=await read(p.path);const {path,...expected}=p;if(!eq(pin(t),expected))throw Error("Part mismatch: "+path);parts.push(t);}
const text=parts.join("");if(!eq(pin(text),manifest.whole))throw Error("Whole input mismatch");
const result=Function(await read("check_source.js")+";return checkSixThirteenSelected;")()(JSON.parse(text),U,G,P);
if(!eq(result,JSON.parse(await read("AUTHOR_CHECKS.json"))))throw Error("Saved source checks mismatch");
if(result.checks_failed)throw Error("Source check blocker");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
