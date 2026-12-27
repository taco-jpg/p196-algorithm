import fs from "node:fs";
import path from "node:path";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
const root = path.resolve(process.argv[2] || path.dirname(fileURLToPath(import.meta.url)));
const output = path.resolve(process.argv[3] || path.join(root, "reproduced"));
const builder = fs.readFileSync(path.join(root, "build_source.js"), "utf8");
const inputRaw = fs.readFileSync(path.join(root, "BUILD_INPUTS.json"), "utf8");
const pin = raw => {
  const b=Buffer.from(raw,"utf8");
  return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
    git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
};
const eq = (a,b,label) => {if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);};
eq(pin(builder), {"bytes":21179,"sha256":"22529e7e5f2ff436e1152e8a41cfcc4a2cc7273f48603a8cc541f0e2582e1cdc","git_blob":"c5d6fad473d5d0892a93c519a97c256fc0a1a81c"}, "builder identity");
eq(pin(inputRaw), {"bytes":453817,"sha256":"84c79997f4d4de60b0125918506840c5ac8ca003701a4e32230319332b9d70cc","git_blob":"03308aea760214216fb8ae42e2c6427a6c44bd18"}, "input identity");
const build = new Function(builder+"\nreturn build;")();
const first = build(JSON.parse(inputRaw));
const second = build(JSON.parse(inputRaw));
eq(first.files,second.files,"two whole source builds");
const expected = {
  "GroupThreeModNinetyNineFiniteCenterWitness.lean": {
    "bytes": 42199,
    "sha256": "ff205d59871a4912f5a099de37cb1b6bf4593e179b7321841a1a513a64b6b124",
    "git_blob": "bf3b7bb391e4293f2223af0a4dc50c61a03200dc"
  },
  "ImportedAudit.lean": {
    "bytes": 12424,
    "sha256": "f1f67fb04e47f422f243ff7eb7418a411a785439816343f54ca5e76278b047f9",
    "git_blob": "ce91777cc94a97b610642a9ecb5f08d402cfeaa4"
  },
  "ENDPOINTS.json": {
    "bytes": 24502,
    "sha256": "08eecc830559a513a5a15b86a506c47a23d707d2a3bab213bf65ff9f4241beb8",
    "git_blob": "01cf3cabd8eaff812cc482b60196d117519cddfa"
  },
  "EXACT_ROWS.json": {
    "bytes": 26162,
    "sha256": "669e16f8c0d42872d3d4d4b96288307af8a14e386213ce0f91d842aa0e9e7d26",
    "git_blob": "49faf20d459bc8f996df1a8ccac15154c46037ba"
  },
  "PROVENANCE.json": {
    "bytes": 1653,
    "sha256": "5f65c151a668d22b7371a05ab8bf4ffab146f6302565b9064b9d0ede8b4682ac",
    "git_blob": "0a4b480d9868b0ebb8e3ee93e98759562a2c141d"
  },
  "AUTHOR_REVIEW.json": {
    "bytes": 16402,
    "sha256": "1629690b3eb4c768dc554346ef264780f23cd58037203ab2b2a0c4da7992a0ed",
    "git_blob": "7abb63d4315482795eb613ae1c35baa2e566d0cb"
  },
  "FOUNDATION_API.json": {
    "bytes": 4699,
    "sha256": "8f5438f98e1df7460dafe14d277309fc5155e990f2af755584d418ac78d5cf38",
    "git_blob": "d76ac3c67038c855ace4e1a8fda07065fa0189ba"
  }
};
eq(Object.keys(first.files),Object.keys(expected),"file set");
fs.mkdirSync(output,{recursive:true});
for(const [name,raw] of Object.entries(first.files)) {
  eq(pin(raw),expected[name],"pin "+name);
  fs.writeFileSync(path.join(output,name),raw);
}
console.log(JSON.stringify({status:"PASS_DATA_ONLY",files:Object.keys(first.files).length,
  checks:first.report.passed,findings:first.report.findings_count,
  whole_outputs_identical:true,native:0,graph_census:0},null,2));
