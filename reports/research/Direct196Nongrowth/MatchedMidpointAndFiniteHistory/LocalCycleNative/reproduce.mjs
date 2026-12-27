import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=path.resolve(process.argv[2]||".");
const expected={
  "builder": {
    "bytes": 20984,
    "sha256": "b0677305569b01bda96baa388210b298e3b7a2539a5fc2ab3f2157cc7fa22022",
    "git_blob": "df00daa764fe4635cef7b21f3ab358705b27b32e"
  },
  "input": {
    "bytes": 184955,
    "sha256": "16abf3988eb585d39f23f3bcb09300a3d79216f2d5df9239307b3d21ad7f5d16",
    "git_blob": "10819f26b436c9511131d235835a2898b6fcf798"
  },
  "outputs": {
    "NATIVE_SOURCE_HANDOFF.json": {
      "bytes": 14407,
      "sha256": "c84babe87f5beaf3cf6516392bff06632204b744c8029e3023b8def078c091ea",
      "git_blob": "ac49cf2a6ed8bd43e63221dc08295feb5c1aeda9"
    },
    "FULL_ENDPOINTS.json": {
      "bytes": 6800,
      "sha256": "4d922cef537c064cd65dae91a9f53236d6671c5bcf2546f7788a0631a8a0712e",
      "git_blob": "8f5861210f79c92ce656c206885b5c5235c43b72"
    },
    "HANDOFF_DATA_CHECK.json": {
      "bytes": 44094,
      "sha256": "5949a65108fe0008761df07ebcdb3c40be042260f8411acd199efc1744a4e785",
      "git_blob": "563b1bfc2f3fc89310347a095a6f7a381b2e74c9"
    },
    "SOURCE_PAYLOAD.json": {
      "bytes": 15836,
      "sha256": "64dd097ae4529ce0bf1ecfa091b424151b8cac0e5c8f6de9b74e30f9b4a687b9",
      "git_blob": "130ffdbec0b53b92829db566d8379c35ed884116"
    }
  }
};
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length),Buffer.from([0]),b])).digest("hex")};}
function exact(raw,p,label){const q=pin(raw);if(JSON.stringify(q)!==JSON.stringify(p))throw Error(label+" pin differs");}
const code=fs.readFileSync(path.join(dir,"build_handoff.js"),"utf8"),raw=fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8");
exact(code,expected.builder,"builder");exact(raw,expected.input,"input");
const output=new Function("input",code)(JSON.parse(raw));
const names=Object.keys(output.files).sort();if(JSON.stringify(names)!==JSON.stringify(Object.keys(expected.outputs).sort()))throw Error("membership");
for(const n of names)exact(output.files[n],expected.outputs[n],n);
const target=path.join(dir,"reproduced");fs.mkdirSync(target,{recursive:true});for(const n of names)fs.writeFileSync(path.join(target,n),output.files[n]);
process.stdout.write(JSON.stringify({status:"PASS_SOURCE_HANDOFF_ONLY",checks:output.report.passed,findings:output.report.findings.length,whole_outputs_exact:true,native:0})+"\n");
