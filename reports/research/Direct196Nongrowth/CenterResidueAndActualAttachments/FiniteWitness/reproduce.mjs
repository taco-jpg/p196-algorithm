import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=path.resolve(process.argv[2]||".");
const expected={
  "builder": {
    "bytes": 26552,
    "sha256": "0e7ac76f310b6129060c7b5289d2e10948b6f0c19b10325c0f3b0d8a22bf097a",
    "git_blob": "16bad08041d55663a51328ec064a652938421b14"
  },
  "input": {
    "bytes": 265902,
    "sha256": "268806d5211efa64ae07eaaf99ac62653e1381db0138f17c07cdf77a194a6eed",
    "git_blob": "81c185cf00ff33d9552e064fa4efb3515f493f30"
  },
  "outputs": {
    "GroupThreeFiniteCenterWitness.lean": {
      "bytes": 38793,
      "sha256": "7c1ded17723690ef882f4905736ffe18ab0ff2d1f3424c96479d334f8b30637a",
      "git_blob": "7aad3f2ab55cacc0dca5a73b93be6a3b79441984"
    },
    "full_type_audit.lean": {
      "bytes": 10423,
      "sha256": "93f87e944a06f440ae1a94d00528dadfde75d37e99b5c00fa7961b32f4640411",
      "git_blob": "291d4cc4a37ba57547790871d679756fec12e154"
    },
    "ENDPOINTS.json": {
      "bytes": 20743,
      "sha256": "94af5b74bcdead9d2b7bd4422cdbf159a8729049e540ca44f10c5b5e3d52ecb4",
      "git_blob": "e5f086ee13261616d30edc3898eaeb7ae45a3908"
    },
    "EXACT_ROWS.json": {
      "bytes": 21224,
      "sha256": "2ccb273b9be2a9a96053acbd35deb36b5340d515bd03215fe932b59a25a105d2",
      "git_blob": "b8a2505a98a9cbc74321e83cf3d97283d91b23ed"
    },
    "FOUNDATION_API.json": {
      "bytes": 4699,
      "sha256": "8f5438f98e1df7460dafe14d277309fc5155e990f2af755584d418ac78d5cf38",
      "git_blob": "d76ac3c67038c855ace4e1a8fda07065fa0189ba"
    },
    "PROVENANCE.json": {
      "bytes": 6242,
      "sha256": "07d7e7f0d106f33034a51e6b70f0515bc2666deb00a77294ba8a5e9f39d9c174",
      "git_blob": "c167ed81e418928e30e7906b129878e82a7d25ac"
    },
    "AUTHOR_REVIEW.json": {
      "bytes": 76996,
      "sha256": "c578465b3ef52dcdd4a592afb8ca046f6e43a0e5004df71b0f26b38bdfc77833",
      "git_blob": "abca80924603dc2bb5866f0154adf0cd68a5650b"
    }
  }
};
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length),Buffer.from([0]),b])).digest("hex")};}
function exact(raw,p,label){if(JSON.stringify(pin(raw))!==JSON.stringify(p))throw Error(label+" pin differs");}
const code=fs.readFileSync(path.join(dir,"build_witness.js"),"utf8"),raw=fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8");
exact(code,expected.builder,"builder");exact(raw,expected.input,"input");
const output=new Function("input",code)(JSON.parse(raw)),names=Object.keys(output.files).sort();
if(JSON.stringify(names)!==JSON.stringify(Object.keys(expected.outputs).sort()))throw Error("membership");
for(const n of names)exact(output.files[n],expected.outputs[n],n);
const target=path.join(dir,"reproduced");fs.mkdirSync(target,{recursive:true});for(const n of names)fs.writeFileSync(path.join(target,n),output.files[n]);
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_CONSTRUCTION_ONLY",checks:output.report.passed,findings:output.report.findings.length,whole_outputs_exact:true,graph_search:0,native:0})+"\n");
