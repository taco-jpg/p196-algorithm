"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 11193,
    "sha256": "872d0d9fbb99bf24626206211218fa9f85e01a8d332db740a3470afeaedbf7f6",
    "git_blob": "e439d9bd35ba3f38fca1f38976f069c0bb552ddd",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 368658,
    "sha256": "1396dbefaa958ec9b1e462b13fc19523583751a2ee581d9143838a4ac64979b5",
    "git_blob": "9554b3b722d0775d9291273b71f919d0a261fd27",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "generic_source": {
      "bytes": 15357,
      "sha256": "d4b91069966acc3528df1bd46a3a378e08991b33759bd96eca15a71f3fbc1a04",
      "git_blob": "d74b2a4f5aa324de58109529cc52d363fa2ba6cf",
      "path": "generic/GroupThreeCutEightFourFollowing.lean.txt"
    },
    "generic_audit": {
      "bytes": 2687,
      "sha256": "4a33d1655e6decd5f5ed4a589fe600c9d244368c798ebe71a790e7923c85ba8d",
      "git_blob": "20ae1b257d4a237736886b8941b806c0078d76af",
      "path": "generic/ImportedAudit.lean.txt"
    },
    "generic_metadata": {
      "bytes": 5136,
      "sha256": "6bedc1f1c8c6debac287d233aaec37a03c88c673f81ca5a1f3f9de36a36d75a8",
      "git_blob": "ad4cb2444029727c0aacfaed6f23b0af6869f545",
      "path": "generic/ENDPOINTS.json"
    },
    "actual_source": {
      "bytes": 4874,
      "sha256": "b44f58b364f4db313158cda499bb220238103546c5d9db19961ff3148807a007",
      "git_blob": "d3b9d24d348c4076a850353d3d8a092b4b3e4f4b",
      "path": "actual/GroupThreeCutEightActualFourFollowing.lean.txt"
    },
    "actual_audit": {
      "bytes": 4028,
      "sha256": "d979b3a8806e52fa95e15465d4a7b415fa812e159036e504e5a9df7925050b0d",
      "git_blob": "a00c8ad293ad0af2ae41eab02615b615f4a69468",
      "path": "actual/ImportedAudit.lean.txt"
    },
    "actual_metadata": {
      "bytes": 8044,
      "sha256": "63e1b86c09a4783251f379acc3d964835dbaac8934c808ffbae2995559dfc55d",
      "git_blob": "70d2646641fb8794712f29ad0c628ba06dc3a079",
      "path": "actual/ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 13555,
      "sha256": "5eb02272903b2a735c20bfbf15eb1243b6668d76279c4f60cdcedfb2d3ace5f5",
      "git_blob": "d289e17351a56d306a90d33e222347b9ed559e98",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 13935,
      "sha256": "d01870382d54c53863605c72d9dfa0af9cf1ac0c7bc7f074de4d03cc176089c0",
      "git_blob": "6b88c7c4dd490079773dd63c3d1a89b70a872a82",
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
