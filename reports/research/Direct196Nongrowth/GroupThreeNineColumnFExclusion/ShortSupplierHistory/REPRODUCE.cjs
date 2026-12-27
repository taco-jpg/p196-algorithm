"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 21653,
    "sha256": "fe6ae5f63f9b7ceebc7973c1694d88913037c71fa67ae2463ba794e9b8e80d59",
    "git_blob": "4480182239f7bcd9cf5e3ef88b02ab642c73d0fc",
    "created": true
  },
  "input": {
    "bytes": 146261,
    "sha256": "a4cde6ee9bbeda0b8575a1349ee329ef64c8823c0ab1538d1970d3fca62d0878",
    "git_blob": "e9b2ce5e0c4f5a9c318b16a6fb6b07bc6a9fa72c",
    "created": true
  },
  "outputs": {
    "source": {
      "bytes": 66845,
      "sha256": "11d182903a1480cfab7d0dcea438097146646146fa77c5bab359ea2d441cf663",
      "git_blob": "b5d98155cafae5249348654cf6a33d3e02227029"
    },
    "audit": {
      "bytes": 2724,
      "sha256": "32ccd9fbc2ec23f2cfa721e58d880162bb4253a5dceee58095721d1b11de60b8",
      "git_blob": "09a388d68596745d750737a2088f8f3ae5c948fa"
    },
    "metadata": {
      "bytes": 5054,
      "sha256": "1536593158e4c0e85c545aefce3ac79ae3c09b66ba50b7f2520a9db7696cf6a7",
      "git_blob": "b1d86a082933acb2a0e9c623996a4ee2f1808a83"
    },
    "edit_recipes": {
      "bytes": 29256,
      "sha256": "8ba19a840ef5373dc8063738fbf8f80fb52574400fe012f6fefaa923bd03ca99",
      "git_blob": "53f7631788340dacac6f795a9806dcd1b54a73bd"
    },
    "report": {
      "bytes": 18930,
      "sha256": "8c951afa5183420cceae936d227c2d585aa34c9baba3c14e337857ff4fb166d9",
      "git_blob": "52540364519eb0a4ee243ab7ed4ec66416eb5cd1"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){const raw=typeof result[k]==="string"?result[k]:JSON.stringify(result[k],null,2)+"\n";const b=Buffer.from(raw);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);fs.writeFileSync(path.join(outdir,k+(k==="source"||k==="audit"?".lean.txt":".json")),b);}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:result.report.checks,findings:result.report.findings})+"\n");
