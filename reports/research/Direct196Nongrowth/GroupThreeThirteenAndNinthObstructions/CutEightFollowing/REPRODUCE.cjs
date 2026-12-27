"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 10191,
    "sha256": "0eb809f66518ffe335869094d25c2823055e5b62dce300c7dbab13428207f464",
    "git_blob": "1e8523e91ea1c7898a95b5baedba4ce77d07bca4",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 436254,
    "sha256": "9696e0d66c6f664f167f6044cf3535938242b3e4c020fc6d1a323826723d8c41",
    "git_blob": "d6084902cfbf608fe3efc51cfd71856bf09770ff",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "source": {
      "bytes": 9626,
      "sha256": "78d23338e39dcc1a8b978235d99a312600dad4273275191f11f54e026f3b7a74",
      "git_blob": "37594231366bd6b6048d5fef2871c85b88f710f6",
      "path": "GroupThreeCutEightFollowingFrame.lean.txt"
    },
    "audit": {
      "bytes": 4610,
      "sha256": "c4a23177c66a858965be9127f93e2d3d32da2159eef1a76ab238dbeae0beaef5",
      "git_blob": "51eb4e3545d302144c2132b7197b666e732abd77",
      "path": "ImportedAudit.lean.txt"
    },
    "metadata": {
      "bytes": 9231,
      "sha256": "5538e40f4b7e6f2ff2ea3b01f2ffc3d12602a03f81dd0a76d76f05c65bb7faff",
      "git_blob": "371f122ce5ea132b731358d169e8a0d973b105f0",
      "path": "ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 5933,
      "sha256": "468bf7160582efe5f8ae44428543b080f22da828038cacfe533716c87424692b",
      "git_blob": "610be4178422bea9b5664015bbb6775f4500207e",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 12338,
      "sha256": "5e6a31f4917a6122825c8e2c98a94aa76c8683275ef34a7ab0875af7f1723a8d",
      "git_blob": "29aebb8dcfad903584cfb77ed3f490f61786f309",
      "path": "AUTHOR_REPORT.json"
    }
  },
  "diagnostic_solver": {
    "bytes": 6981,
    "sha256": "d1282cdba60d3a20a6a622f58ffa0ab3cc93e749ed6651fe2d50c98f8574e15f",
    "git_blob": "f09d1efde917697435f4a4480eb5f2ed1ecdfe18",
    "created": true,
    "whole_readback": true
  },
  "diagnostic_input": {
    "bytes": 478729,
    "sha256": "2ecf14c230660f6e528f2c06ea73aec4fe6fb0b17a4b47a62800a752d2b4a64f",
    "git_blob": "6131987379b9214203f1097399714ed0b0241bfc",
    "created": true,
    "whole_readback": true
  },
  "diagnostic_report": {
    "bytes": 6690352,
    "sha256": "dcc6f5ed2e339a219dedc89134f0540dbbfa4369375e1a2a4a40164f396d64c6",
    "git_blob": "5fb58e8d4a9451b03c95d42c51c6ad5a4fcc7757"
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
function exact(raw,n){const b=Buffer.from(raw);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Output mismatch");return b;}
const [mode,code,input,outpath]=process.argv.slice(2);
if(mode==="build"){
 const r=new Function(readPinned(code,pins.builder))()(JSON.parse(readPinned(input,pins.input)));
 fs.mkdirSync(outpath,{recursive:true});
 for(const[k,p]of Object.entries(pins.outputs)){const raw=typeof r[k]==="string"?r[k]:JSON.stringify(r[k],null,2)+"\n";fs.writeFileSync(path.join(outpath,p.path),exact(raw,p));}
 process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:r.report.checks,findings:r.report.findings})+"\n");
}else if(mode==="diagnostic"){
 const r=new Function(readPinned(code,pins.diagnostic_solver))()(JSON.parse(readPinned(input,pins.diagnostic_input)));
 const raw=JSON.stringify(r,null,2)+"\n";fs.writeFileSync(outpath,exact(raw,pins.diagnostic_report));
 process.stdout.write(JSON.stringify({whole_report_exact:true,scope:r.status,summary:r.summary})+"\n");
}else throw Error("Usage: node REPRODUCE.cjs build|diagnostic CODE INPUT OUTPUT");
