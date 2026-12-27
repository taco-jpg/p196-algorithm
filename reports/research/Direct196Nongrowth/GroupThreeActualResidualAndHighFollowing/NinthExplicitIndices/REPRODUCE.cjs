"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 5357,
    "sha256": "0a4cb774a94bbd3d7b8ce80bb8d861e3d2f2380146e532ef3d48c95c9d305a58",
    "git_blob": "e297f5324c5c8a7d81df9edbc1e07d9aaf389e95",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 78370,
    "sha256": "bda57a529f2a7157940f448613293819d73e1c927fbc5007377074605afaa09c",
    "git_blob": "dd60ce2d1162dda7cc0ee96efebd335f4d74e3a7",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "generic_source": {
      "bytes": 15386,
      "sha256": "675d89fa699bdc88fd7046017baf33e2d01d80a1743ad585d8ee5d861ae135b5",
      "git_blob": "96bf5d91c3a7aba836c95746213fec8df2bd2016",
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
      "sha256": "1c4ba29cc80476dbd67c34f34b759e45e1fcd659b0b2f22a0c6515596093883d",
      "git_blob": "49d8143242980ea8d01181c7ea307c0a7b52f635",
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
    "history": {
      "bytes": 7842,
      "sha256": "f132795d7a120ca91184fe971b0bb5893fc991670163003292fdadf81d2babc4",
      "git_blob": "aea3265b736105f3e384e04aa110b985354dd42b",
      "path": "history/NORMALIZATION.json"
    },
    "report": {
      "bytes": 5324,
      "sha256": "5be594fd7aca19c5adbeccb42d276a56ad50a864fc153a986944da1e6e6d15b0",
      "git_blob": "e06ae70b487283b0aeaeedb45f07e81c7e95e424",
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
