"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 12873,
    "sha256": "014c61ee7326d2296b973d2a8245d01be1e38fd46fd9d0edea2db4d14598908c",
    "git_blob": "9b2e56f0b4391b4524c7c7b4b20a0f81eb0b08b2",
    "created": true
  },
  "input": {
    "bytes": 365296,
    "sha256": "f84871c15efd210fa7fa5d8cfac3aa75298a0ab005020a8645d19bccde697c12",
    "git_blob": "2c4ac7db0eadc1f003ef1e0329546a4629221213",
    "created": true
  },
  "outputs": {
    "source": {
      "bytes": 5184,
      "sha256": "26851f7da7949b2b825458a88c188cb21fa0931871eb84fdcadfc23663299a4d",
      "git_blob": "d8e37d62b7a6e30cfe56d1d30263432d7403c66b"
    },
    "audit": {
      "bytes": 646,
      "sha256": "2330a434cc1d26b0cb827ec850abe9cae0113dda9636707bdf2d387be1237d53",
      "git_blob": "c51d4321931d0c9eca0d69a07183c13ca2230958"
    },
    "metadata": {
      "bytes": 3004,
      "sha256": "c836162c0a432e2b40581bce72696309656a97dd90f469598a1ed7a54dd092b3",
      "git_blob": "95ba25501f53fd714af6ad5a27893a09c0e832f8"
    },
    "report": {
      "bytes": 4856,
      "sha256": "6e008c8996fb8b91d6982d76794bad0c8a8e7c7a6ef30237c754be5cf33ffa1a",
      "git_blob": "1cfaef2d22628f24f12855dfb340887c37e43706"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){const raw=typeof result[k]==="string"?result[k]:JSON.stringify(result[k],null,2)+"\n";const b=Buffer.from(raw);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);fs.writeFileSync(path.join(outdir,k+(k==="source"||k==="audit"?".lean.txt":".json")),b);}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:result.report.checks,findings:result.report.findings})+"\n");
