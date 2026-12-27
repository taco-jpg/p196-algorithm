"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 10111,
    "sha256": "615135c8dc8e79c85a505a2246cc950521421714f3c4e4313f137856a85a5d2a",
    "git_blob": "242a4a0c769f35d64c1dc83608ab91ead386cdb4",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 343035,
    "sha256": "1807cdc6bd4e1f6b9d786b5c84aa2c24732fcf2e6d2150b5b6b4cb5ca74d33e4",
    "git_blob": "7ed47eaa28d2a783869b7153b8530169d88f9587",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "generic_source": {
      "bytes": 26719,
      "sha256": "dfef9c2bed0f13918c12350f415c1999dd6d0db6aeddecd5d1fa72617d1673cf",
      "git_blob": "48c48de8360b63c64a33071cc3f00429ff2d8277",
      "path": "generic/GroupThreeCutEightFourFollowing.lean.txt"
    },
    "generic_audit": {
      "bytes": 4670,
      "sha256": "5a1774ea9b8fd81e6768efb3823461006c1e6cab50003522d43290f3e56a6c61",
      "git_blob": "7b4c149f64db67d147e30af3ced52464c896a5f1",
      "path": "generic/ImportedAudit.lean.txt"
    },
    "generic_metadata": {
      "bytes": 8234,
      "sha256": "b0acb17a1f89e5dc766d65e424543ced7a6e6e87cd4c89c754d10b7d2716f6c7",
      "git_blob": "c8190cbcf73979a1b8ffcf6bd26d628e41c4f341",
      "path": "generic/ENDPOINTS.json"
    },
    "actual_source": {
      "bytes": 9104,
      "sha256": "135d17b5250bdae8194552637e35d5d9d7bf7abc88d62f43fdb45b84670e62e7",
      "git_blob": "408b92a0c239bf93a3a87af014d855afae1a964d",
      "path": "actual/GroupThreeCutEightActualFourFollowing.lean.txt"
    },
    "actual_audit": {
      "bytes": 8013,
      "sha256": "1cc7de6d34ca9e49378e0810efaf21f3e00148c92ff78c07cbdac4d2ed324c55",
      "git_blob": "23a41ff460628ce6e0cf2627b4ae9fbad52db8c0",
      "path": "actual/ImportedAudit.lean.txt"
    },
    "actual_metadata": {
      "bytes": 15524,
      "sha256": "4d0492c96972f95dc6b4b0ed5a0f97d7d5421c78d1afee009c864a7859578324",
      "git_blob": "f601f7b6aa5ef91b635b2949065a2bf0a1b24763",
      "path": "actual/ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 26855,
      "sha256": "5433048faf3d75ae7deeb1fac91975f11b83db65c788642ea1969df61e857085",
      "git_blob": "f1a17a490fc341ec9af10acba2dd31ffdc11968a",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 12457,
      "sha256": "5921048303a3021d63f2eb68264388222c64cd97d6f49853354e54119e376d99",
      "git_blob": "8ce39f2b29c65316d3fbb3f532dff8a0074042d8",
      "path": "AUTHOR_REPORT.json"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const r=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));
for(const[k,p]of Object.entries(pins.outputs)){
 const raw=typeof r[k]==="string"?r[k]:JSON.stringify(r[k],null,2)+"\n",b=Buffer.from(raw);
 if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);
 const dest=path.join(outdir,p.path);fs.mkdirSync(path.dirname(dest),{recursive:true});fs.writeFileSync(dest,b);
}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:r.report.checks,findings:r.report.findings,native:false})+"\n");
