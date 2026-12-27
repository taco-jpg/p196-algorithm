"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 15063,
    "sha256": "73c839a49977460cd0f8e354ac92ddd63c2d1b05d7f58b78faeb5680fd370c27",
    "git_blob": "1e588c089d57b03ae664bb0d77009c95c7755795",
    "created": true
  },
  "input": {
    "bytes": 544727,
    "sha256": "2108e9cb21edd168618beff54f7c891f098628666d8759a70a0e82073d7f4a72",
    "git_blob": "e19b08d6abc7fd1d755f1b9df17bea746cd584cf",
    "created": true
  },
  "outputs": {
    "source": {
      "bytes": 9720,
      "sha256": "6fd9be668cd4d1b2dd4e15cabfb28a5418890458bd08178f195a9bfd362a6c80",
      "git_blob": "3a40b0df50e8c2019a4e99bc43d150a074fc55d4",
      "path": "GroupThreeCutEightActualLowerFrame.lean.txt"
    },
    "audit": {
      "bytes": 3774,
      "sha256": "96daaaff370a9c713aae56abf1e8598f669dfaa1fcc9d106f66fa4737d190cab",
      "git_blob": "a000980e78a8400ea6256d1cad6bd684763645d4",
      "path": "ImportedAudit.lean.txt"
    },
    "metadata": {
      "bytes": 8366,
      "sha256": "019dc6ccf98ebb172359b1bf4990827a5daf39dc4b5d5a82ebb7a97325bc2158",
      "git_blob": "ad7ef73da032f1005dfcc4ee62f8a36fb05a4c25",
      "path": "ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 11143,
      "sha256": "84d610fc1be66aea6194e735b2c82647edd497fe9396b685ec0511315eed7c9f",
      "git_blob": "2e109cad8aee2212494bba1b27f157161e8f9610",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 20126,
      "sha256": "7023bd26a0258909979937eb2aa9972a3ce7997590744a5f1787a9699eb2a811",
      "git_blob": "df32a54ff23cb512595aefadc690956386cb55e0",
      "path": "AUTHOR_REPORT.json"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));
fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){
 const raw=typeof result[k]==="string"?result[k]:JSON.stringify(result[k],null,2)+"\n";
 const b=Buffer.from(raw);
 if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);
 fs.writeFileSync(path.join(outdir,p.path),b);
}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:result.report.checks,findings:result.report.findings,native:false})+"\n");
