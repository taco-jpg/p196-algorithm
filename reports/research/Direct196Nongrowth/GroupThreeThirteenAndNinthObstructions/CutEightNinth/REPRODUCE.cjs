"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 11370,
    "sha256": "4809ff695c4df57e0abee81402264711ddad2af80f1221c300ba936bfee8872a",
    "git_blob": "909692598b7497e4a075136e78a22b1b26b0cc45",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 321153,
    "sha256": "e11fa3af891c3780cb5de2519341e21044f6c92fd3b7d3f76afea45f61eaed1a",
    "git_blob": "c4f3fdfa5a8a10d0289bd7a32e18806928784969",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "generic_source": {
      "bytes": 13051,
      "sha256": "57a4adcdd4ca5f4c353fa21559b47d78f0cbb1081a0ac18f7cea9719b671dd5b",
      "git_blob": "4e2e41afe371f33e71d0b58bf58032399d04d020",
      "path": "generic/GroupThreeCutEightNinthObstruction.lean.txt"
    },
    "generic_audit": {
      "bytes": 4816,
      "sha256": "7958bf6ad4d12442ac20159db563719cf6ad3372115001bbe9a7afbe19b4c795",
      "git_blob": "3096d28cc56f2a4d9a7fd7802fb70ff753edaf1c",
      "path": "generic/ImportedAudit.lean.txt"
    },
    "generic_metadata": {
      "bytes": 9037,
      "sha256": "bf3930ff9cd1620c9eb988c4c8053c81f5892928132cffc037cbb826d2e67456",
      "git_blob": "e87962ffc13dc3cc120ac42c7552ed0c2a16ed51",
      "path": "generic/ENDPOINTS.json"
    },
    "actual_source": {
      "bytes": 5051,
      "sha256": "4e3d1ad8afce2a982b39eca4e4596e02447c7011ce420fa611092fb29021081a",
      "git_blob": "1fa58a1e507c2aade5c42ae102b74111729b0572",
      "path": "actual/GroupThreeCutEightActualNinthObstruction.lean.txt"
    },
    "actual_audit": {
      "bytes": 3915,
      "sha256": "3b881f94871b89d9e76b09a0eb326f4513bbb28f6e6bc65d34c68c1f5d2698aa",
      "git_blob": "70a344adca3fc1bfcb0eae07a8ade8f5728ec386",
      "path": "actual/ImportedAudit.lean.txt"
    },
    "actual_metadata": {
      "bytes": 7791,
      "sha256": "9b039c1f161beea94a51bdae0df8b955b86257ed6f4d715d493e6ed75467f994",
      "git_blob": "f2ba3926cd7955d6d44a84d39f051f0fbeda07dd",
      "path": "actual/ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 7863,
      "sha256": "fb55944cd6aa0a8734d59a145ff3849e231889ae95d02a1479bdb0d37743be17",
      "git_blob": "9b18c7a8faa78cc1a5a85d75475c2d0849590fc7",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 12851,
      "sha256": "54329c4558cad59443f4ff5c69edd392498095065403f4a22de4196827ad3c56",
      "git_blob": "65d9db795d4f695c278e0f55db6576a19c66cd6a",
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
