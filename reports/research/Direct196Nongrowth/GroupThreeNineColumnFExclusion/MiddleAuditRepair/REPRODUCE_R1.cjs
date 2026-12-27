"use strict";const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 11422,
    "sha256": "5846619bb131dbd71b7b350baae9182df865c2d178b0689ba6913f1fddc9d344",
    "git_blob": "39349c90f3e91a50348e9a25dec444603aab0021",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 461366,
    "sha256": "1ff3c4d043ce998ec2a39eab28dace19e05385832c3103888d238a3135001687",
    "git_blob": "396c34da753da71f93219929b21b39c1299ee73a",
    "genuine_blob": true,
    "full_readback_exact": true
  },
  "outputs": {
    "source": {
      "bytes": 41050,
      "sha256": "789781f5f0e20850c0edb35529bc1d4dfaa1488f381d62d355b633e1123f7a67",
      "git_blob": "46997f0f7052991432dcf40dd6ef9d88623c2eb7"
    },
    "audit": {
      "bytes": 1453,
      "sha256": "c7d57de54ee16cb05b08143d1ea15ef03c38d085d8b1052a6eaabdf7aa3b7df2",
      "git_blob": "d912c669eca24436d93a7b903ccf5e9883856a1b"
    },
    "metadata": {
      "bytes": 2273,
      "sha256": "c7535b95849565b7d3eea1232af18cafaa139b6b43d6d98ad6b43aa85341c03b",
      "git_blob": "652b18d25a6e317ab25fa3894fe5b88aa4731b9d"
    },
    "provenance": {
      "bytes": 4139,
      "sha256": "6ae40e5f23f17af0037211136e74972a4cd7150b9689524e938e83086908ac80",
      "git_blob": "f1178a609e575ac7f18dcf7806ab33f54c840792"
    },
    "report": {
      "bytes": 10348,
      "sha256": "1bb22b8cb0cda665b03c0aab809ac7a9b7c51251459748b585472db0105c6995",
      "git_blob": "94e8f138bfee44fd899a4ec8d917e250a12040d6"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD_R1.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder)+";return buildFOneAZero;")()(JSON.parse(readPinned(input,pins.input)));fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){const raw=result[k],b=Buffer.from(raw);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);fs.writeFileSync(path.join(outdir,k+(k==="source"||k==="audit"?".lean.txt":".json")),b);}
const r=JSON.parse(result.report);process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:r.checks.length,findings:r.findings.length})+"\n");
