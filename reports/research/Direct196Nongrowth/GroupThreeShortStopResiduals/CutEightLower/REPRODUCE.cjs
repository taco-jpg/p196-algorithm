"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 15454,
    "sha256": "08d66296505d6cc80cf8c49c9e736f7218d74b256f99daa99c06d0f59328bd9e",
    "git_blob": "cc3fe7a3f44d294cdad60d64e1f68a833f245aa7",
    "created": true
  },
  "input": {
    "bytes": 339999,
    "sha256": "ca78758209b24f0d3df0071981ab6a7f3f0561e6aea530bf9c38d63438bc2e4d",
    "git_blob": "c0843a1011ad7f1503d2a0f1579631999545f4a3",
    "created": true
  },
  "outputs": {
    "source": {
      "bytes": 40090,
      "sha256": "c995baf7108e0a8b4d3aab98088e508d267c7dc06ab27730fcf71618ef846f8b",
      "git_blob": "16c6fb61d1dddd9776c69b2f72002ccb63e98c26"
    },
    "audit": {
      "bytes": 2038,
      "sha256": "6084e57363255e006e70e166023d4cf56053877f74b080dbe6382a7d9414e28f",
      "git_blob": "432b6959aa7bf77d7d71291e2e898938d45d9ef4"
    },
    "metadata": {
      "bytes": 2900,
      "sha256": "6dd88439931d56088d886f728e8ad1c285967dc9fc33250bb1612450176e93f3",
      "git_blob": "bba1d8de0449ad70fdb60e47ef5367e2ddc6e4af"
    },
    "provenance": {
      "bytes": 3269,
      "sha256": "3a32e97836a6aaed9eb6219a46546ad66b9746b6cf9b86bcf39f33d2219d217c",
      "git_blob": "85bf9a5fbbdd96101adccd1a295708f2dc09c8ad"
    },
    "report": {
      "bytes": 26904,
      "sha256": "4f58fb684896cbfda164900753756c9c3bbfaaaa28880467fcf5c15c10c27f7f",
      "git_blob": "fc2f64fae32949acd0afa96ec50338330c1cf5b1"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){const raw=typeof result[k]==="string"?result[k]:JSON.stringify(result[k],null,2)+"\n";const b=Buffer.from(raw);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);fs.writeFileSync(path.join(outdir,k+(k==="source"||k==="audit"?".lean.txt":".json")),b);}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:result.report.checks,findings:result.report.findings})+"\n");
