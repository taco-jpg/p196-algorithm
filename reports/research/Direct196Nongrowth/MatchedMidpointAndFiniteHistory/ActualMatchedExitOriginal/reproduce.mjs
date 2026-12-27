import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=path.resolve(process.argv[2]||".");
const expected={
  "builder": {
    "bytes": 31049,
    "sha256": "5cf8f4bd7c52195cefdce82b99223d520d32d9edf21fee186f239b02a1fbc975",
    "git_blob": "854392698b4f92853dcd84e52e43c3efb99de97d"
  },
  "input": {
    "bytes": 982169,
    "sha256": "a4e4f65248e19556235bf3eadbf5de18b75e974240aa04c38018ee8a98b94b03",
    "git_blob": "5f37b411ab0a2ad023f528c9d14f55fb0cdaea40"
  },
  "outputs": {
    "ActualElevenOlderThirdGroupThreeMatchedNineExit.lean": {
      "bytes": 137529,
      "sha256": "bd8afd90e5375d116af6208f0bfd67dbf3555e96f1ffc7bb70f6cbba97a2f3f7",
      "git_blob": "2b7164ca2fd83bd7479a3f99ba532a9dd7da6fc0"
    },
    "full_type_audit.lean": {
      "bytes": 166572,
      "sha256": "446a6845a3fc16a7fe426726cbcca73d5910bf4b459ce4a2f15f8dc2ef1f9c6e",
      "git_blob": "f8e83f95f06fb08321838689e044aa938fadede0"
    },
    "ENDPOINTS.json": {
      "bytes": 300479,
      "sha256": "25ade818ec19f2bee07b38d4654d75d6e0e4dbf4e3de6ebc75c301361282a8e4",
      "git_blob": "7af9dcb521ba56995de5a09d5e4e289086ca6a69"
    },
    "API_MAP.json": {
      "bytes": 5567,
      "sha256": "d289a638bc942c194eb815839569b09c3a33644c4aa6c636d18b02d013c1a2e3",
      "git_blob": "83506f641d4836ba685a5a5ff2ffe11c845a4ede"
    },
    "PARENT_INVERSE.json": {
      "bytes": 303706,
      "sha256": "e32b9bd6674b25067af74cd5b1a4921a852487bcbe50509bd94a6ca9330c0fa3",
      "git_blob": "52691e2a9f9dc08b7d24c74cca91b06187ea95b8"
    },
    "PROVENANCE.json": {
      "bytes": 2942,
      "sha256": "cf580031498f93a0800ab92521ac1ebf99955cd1809e56196f555be6b512f697",
      "git_blob": "b92be0dd963ea56f5f2a6a5c8293d0efb0857fc3"
    },
    "AUTHOR_REVIEW.json": {
      "bytes": 45932,
      "sha256": "eea62cd1d528519f1e70040c78a24fe0e4b27a14ea4d38bd5025589839bc2836",
      "git_blob": "fe6c07d65241ddad3a3a8c8ba9c9e98a731cb15b"
    }
  }
};
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length),Buffer.from([0]),b])).digest("hex")};}
function exact(raw,p,label){const q=pin(raw);if(JSON.stringify(q)!==JSON.stringify(p))throw Error(label+" pin differs: "+JSON.stringify(q));}
const code=fs.readFileSync(path.join(dir,"build_source.js"),"utf8");
const raw=fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8");
exact(code,expected.builder,"builder");exact(raw,expected.input,"input");
const output=new Function("input",code)(JSON.parse(raw));
const names=Object.keys(output.files).sort(),want=Object.keys(expected.outputs).sort();
if(JSON.stringify(names)!==JSON.stringify(want))throw Error("Output membership differs");
for(const n of names)exact(output.files[n],expected.outputs[n],n);
const target=path.join(dir,"reproduced");fs.mkdirSync(target,{recursive:true});
for(const n of names)fs.writeFileSync(path.join(target,n),output.files[n]);
process.stdout.write(JSON.stringify({status:"PASS",checks:output.report.passed,findings:output.report.findings.length,outputs:names.length,all_bytes_exact:true,native:0})+"\n");
