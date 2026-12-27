import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 290573,
    "sha256": "c8715f3134a28ca2c621f5e2d74fd854a9bfa11996a9f5f4d2bb81c2ce304086",
    "git_blob": "5f84f098d48d1c605776fd765f34efe07a099f65",
    "created": true,
    "full_readback": true
  },
  "code": {
    "bytes": 9515,
    "sha256": "875b33a316bc5e0248d70aa4d03781dfbd22686bb19ffc145c942460439decc3",
    "git_blob": "9c405a8aee9a9825c32629942f155662f580fa5b",
    "created": true,
    "full_readback": true
  },
  "report": {
    "bytes": 21523,
    "sha256": "2d96dad9e047f32370e3b390184db555452050d3ebacd7c3de385152f6899469",
    "git_blob": "e761ae3a6d39343f66f3c8af913347cf0a620952",
    "created": true,
    "full_readback": true
  },
  "outputs": {
    "CurrentSixZeroDepartureThirdPrefix.lean.txt": {
      "bytes": 42953,
      "sha256": "f1fe29670233a9dad934b66c726ef48ef60ee7139ec7e6975552b2864d15b319",
      "git_blob": "c9eed43346956f488452ed726fef40bed69bc691",
      "created": true,
      "full_readback": true
    },
    "ImportedAudit.lean.txt": {
      "bytes": 8713,
      "sha256": "3a3ccc676b2f82cb837d10268448268a186f0ce4ed9df4f8b12ced87683b9835",
      "git_blob": "2725fed43fcd2a9ba9d99ab469c49b74974f3fd2",
      "created": true,
      "full_readback": true
    },
    "ENDPOINTS.json": {
      "bytes": 10947,
      "sha256": "7002b063c4232e7a42953dd2818db3530ba16147cc0a9c71d1b6c2e90e950e02",
      "git_blob": "7437d309c016748635fab79e1e7d831b6fd6f2c0",
      "created": true,
      "full_readback": true
    },
    "INVERSE.json": {
      "bytes": 30363,
      "sha256": "6f46750b9ffb9127542634e2ec1e5d3192dd5caa6bae969f7c16232913061a57",
      "git_blob": "5be09f2afb8fec184b41c1027ae6a388c5193f65",
      "created": true,
      "full_readback": true
    },
    "PROOF.json": {
      "bytes": 887,
      "sha256": "41a24637452c8fbc4543a531b9cb9eca2bb7c02e497f779802826f907ed09acb",
      "git_blob": "828d664ac074cd9a21891514664fe11ebcbf582e",
      "created": true,
      "full_readback": true
    }
  }
};

const [ip,cp,rp]=process.argv.slice(2);
if(!rp)throw Error("Usage: node reproduce.mjs AUTHOR_INPUT.json author_checks.js AUTHOR_REPORT.json [output-directory]");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
function same(label,raw,p){const q=pin(raw);for(const k of["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k);}
const ir=fs.readFileSync(ip,"utf8"),code=fs.readFileSync(cp,"utf8"),rr=fs.readFileSync(rp,"utf8");
same("inputs",ir,expected.input);same("code",code,expected.code);same("report",rr,expected.report);
const run=()=>JSON.stringify(new Function("input",code)(JSON.parse(ir)),null,2)+"\n";
const a=run(),b=run();if(a!==b||a!==rr)throw Error("report mismatch");
const inp=JSON.parse(ir),built=new Function("input",inp.builder)(inp.construction);
for(const[n,s]of Object.entries(built.files))same(n,s,expected.outputs[n]);
const out=process.argv[5];if(out){fs.mkdirSync(out,{recursive:true});for(const[n,s]of Object.entries(built.files))fs.writeFileSync(out+"/"+n,s);}
const result=JSON.parse(a);process.stdout.write(JSON.stringify({status:result.status,checks:result.checks,findings:result.findings_count,report:pin(a),whole_reports_exact:true,whole_outputs_exact:true},null,2)+"\n");
