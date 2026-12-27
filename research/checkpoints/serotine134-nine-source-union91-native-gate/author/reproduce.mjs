import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)), root=path.dirname(here);
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const utility=read("author/evidence_utils.js");
const U=Function(utility+";return makeEvidenceUtilities();")();
const G=Function(utility+";return defsGitBlob;")();
const hash=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const same=(pin,text)=>{const actual=hash(text);for(const k of ["bytes","sha256","git_blob"])if(actual[k]!==pin[k])throw Error("Pin mismatch: "+(pin.path??pin.role)+" "+k);};
const manifest=JSON.parse(read("author/INPUT_MANIFEST.json")), files={};
for(const item of manifest.files){const text=read(item.path);same(item,text);files[item.path]=text;}
const docs={};
for(const item of manifest.complete_utf8_documents){const text=item.parts.map(p=>{const text=read(p.path);same(p,text);return text;}).join("");same(item.pin,text);docs[item.role]=text;}
const extraText=read(manifest.extra_inputs.path);same(manifest.extra_inputs,extraText);
const baseline=read(manifest.baseline_controller.path);same(manifest.baseline_controller,baseline);
const input={...JSON.parse(extraText),prefix:manifest.prefix,files,...docs,baseline_controller:baseline};
const normalize=Function(read("author/normalize_targets.js")+";return normalizeTargets;")();
const check=Function(read("author/check_preparation.js")+";return checkPreparation;")();
const result=check(input,hash,normalize);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Returned check report differs");
if(result.checks_failed!==0)throw Error("Source/data checks failed");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,python_executed:false,native_executed:false})+"\n");
