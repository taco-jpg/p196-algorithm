"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 10684,
    "sha256": "72ea6dd28c28ff829ab69ae08b4e89304661703d12358cce682b9ed036926578",
    "git_blob": "5582eada91ac7f29b01e6b6b4c0738a3a9d8a451",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 353034,
    "sha256": "4ad9d43652ada111a98a91937bb5b88d5537f4bdebe7dbc786d658f2683828bb",
    "git_blob": "1b45d3b3cbc6970b62f98faba389bd9e81123408",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "generic_source": {
      "bytes": 20054,
      "sha256": "4565d0f13092fe7627a8b738bff3ea567a3b37123d7ae77103efa742f3f25ce1",
      "git_blob": "b3287b287a378db912fa018eab323bd9a769d43f",
      "path": "generic/GroupThreeCutEightAdjacentGuards.lean.txt"
    },
    "generic_audit": {
      "bytes": 4932,
      "sha256": "3f1f1fcc6bd962e243b0aeb6693a08a4a3eb7cb3179d0d68caecddab16dad08a",
      "git_blob": "56f3e70ef24284dd56f4ccddd40970acf549f07b",
      "path": "generic/ImportedAudit.lean.txt"
    },
    "generic_metadata": {
      "bytes": 9324,
      "sha256": "aeef557c33ceebf5f81958bbb85ae3df66fe5ae14b18ea59110d29de8d96408f",
      "git_blob": "ee01754365d146ecc30e77af692eeff7fe4070cf",
      "path": "generic/ENDPOINTS.json"
    },
    "actual_source": {
      "bytes": 5167,
      "sha256": "f3bf1501ec54eb8ff08f1c92e18f4299a7e5bb2bab21b3f986b12219289fc90d",
      "git_blob": "8095042c2647c349b290f7e3afc52be7c4f61a5f",
      "path": "actual/GroupThreeCutEightActualAdjacentGuards.lean.txt"
    },
    "actual_audit": {
      "bytes": 4269,
      "sha256": "26a3d05fb0754c53ceb16cd017cd705cad3dfde6b4475cbc3520797b4310614b",
      "git_blob": "6fb0226cdb593056d16b379342ef111b701f6d78",
      "path": "actual/ImportedAudit.lean.txt"
    },
    "actual_metadata": {
      "bytes": 8562,
      "sha256": "e8f12ae1113035ac32f9db9d78e78619ea3ded54c35aa4ed36489f2285ed5fe7",
      "git_blob": "02f7fb968b406edad1cdaf070ea3f364ab2d1b30",
      "path": "actual/ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 14585,
      "sha256": "44b3236395403d05982df4a0e0255ddf8b73c6e68f5fa00be1da010dc788a2d4",
      "git_blob": "0763aa67fc4a16a95c7b20a01c73a9123d812f1b",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 11223,
      "sha256": "d5198be6ada249444c33b30a5db86c2e1a3a522682c4b7d89a0533092870f8ca",
      "git_blob": "769ca025d74e2a263adce059b2cce60c90b14fda",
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
