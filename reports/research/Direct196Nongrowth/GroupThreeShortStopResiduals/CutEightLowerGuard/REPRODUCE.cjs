"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 9513,
    "sha256": "379d1e38b17629370e77146b5b5a613765bc330895a2a38eaf71862a1d44eab7",
    "git_blob": "2d8a1979a0eff08afa58b07830886a83b98b1d75",
    "created": true
  },
  "input": {
    "bytes": 335920,
    "sha256": "b092296d42c2153f090a640446d62f5b4bff4c33ac66ec7da431f9a444ea26bc",
    "git_blob": "a4869b797608bc2f5a16872b20ee7b2b405ee4b1",
    "created": true
  },
  "outputs": {
    "source": {
      "bytes": 16124,
      "sha256": "23eecae9cbe8283ad47f09d520bfb324856c769dadae88de63ca7589bdb786a7",
      "git_blob": "c7ae069e5438ea34ef2200388c0507feeb39c41c"
    },
    "audit": {
      "bytes": 3199,
      "sha256": "7d3dab78e587d2b10f45321b2ff556f35aee61e1d31f82895b87f07a8a541008",
      "git_blob": "9285dff189609752e0f41a57fa030ee8005420cb"
    },
    "metadata": {
      "bytes": 6766,
      "sha256": "fdf229c7040e34ac36f40da9309db554ab81554b8044600c12c725576ff33e33",
      "git_blob": "3b6f8b9cc62b34c0d0283c78cd61f226149e869d"
    },
    "provenance": {
      "bytes": 3748,
      "sha256": "5373460c17c0e6cc944fc941c10582c11af927a9a0e34555929f859901e66df9",
      "git_blob": "36f69f093e1cb0d83777a6e31d455b827fa5348d"
    },
    "report": {
      "bytes": 18081,
      "sha256": "918cfd4e03cf6722636cfd70bb3bfc267a4173732006cf40d9c4e97bbc143206",
      "git_blob": "40138fa4b1f2f97aedba67878fc07bd31f033d72"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){const raw=typeof result[k]==="string"?result[k]:JSON.stringify(result[k],null,2)+"\n";const b=Buffer.from(raw);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);fs.writeFileSync(path.join(outdir,k+(k==="source"||k==="audit"?".lean.txt":".json")),b);}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:result.report.checks,findings:result.report.findings})+"\n");
