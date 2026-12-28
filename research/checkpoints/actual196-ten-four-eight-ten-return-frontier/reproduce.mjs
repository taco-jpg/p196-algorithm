import { readFileSync } from "node:fs";
const hashCode = readFileSync("hash_runtime.js","utf8");
const checkerCode = readFileSync("check_source.js","utf8");
const H = new Function(hashCode+";return H;")();
const primaryText = readFileSync("AUTHOR_INPUTS.json","utf8");
const manifest = JSON.parse(readFileSync("AUTHOR_INPUTS_MANIFEST.json","utf8"));
const sameHash = (a,b) => ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
if(!sameHash(H(primaryText),manifest.primary)) throw Error("Primary input pin");
const input = JSON.parse(primaryText);
for(const ref of input.ordinary_references) if(ref.external_file) {
  if(Object.prototype.hasOwnProperty.call(ref,"content")) throw Error("Ambiguous external input");
  const body = readFileSync(ref.external_file,"utf8");
  const pin = manifest.external_files.find(x=>x.path===ref.external_file);
  if(!pin || !sameHash(H(body),pin) || !sameHash(H(body),ref.hash)) throw Error("External input pin");
  ref.content = body;
}
if(!sameHash(H(JSON.stringify(input,null,2)+"\n"),manifest.assembled_input)) throw Error("Assembled input pin");
const source = readFileSync("sources/TenFourEightTenReturnFrontier.lean.txt","utf8");
const audit = readFileSync("sources/ImportedAudit.lean.txt","utf8");
const api = JSON.parse(readFileSync("API_BINDINGS.json","utf8"));
if(source !== input.source || audit !== input.audit || JSON.stringify(api) !== JSON.stringify(input.api)) throw Error("Returned source/audit/API mismatch");
const check = new Function(checkerCode+";return checkTask43;")();
const report = check(input,H);
console.log(JSON.stringify(report,null,2));
process.exitCode = report.checks_failed ? 1 : 0;
