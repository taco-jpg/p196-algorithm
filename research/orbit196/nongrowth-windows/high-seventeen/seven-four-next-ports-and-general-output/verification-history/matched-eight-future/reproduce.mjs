import {readFile,writeFile,mkdir} from "node:fs/promises";
import {createHash} from "node:crypto";
import path from "node:path";
import {fileURLToPath} from "node:url";

const expected={
  "BUILD.js": {
    "bytes": 24486,
    "sha256": "694b3a0757b815cad02ec19de22c5522887ef59c32fbc6430e5bbdd0d1aeeb2d",
    "git_blob": "f8526876a233dc749aad3881ee8f7bccabc1547c"
  },
  "BUILD_INPUT.json": {
    "bytes": 926390,
    "sha256": "6a0fb75ba0a684adf02c8cd7c69892d35a7848cae8b9f335bdddac7a4a2a5c54",
    "git_blob": "d7f021306f12c609784c1d26daef0c3a6fd0515b"
  },
  "CHECK.js": {
    "bytes": 31707,
    "sha256": "e021d2a4caaaca8ce1bf8941a89bc561ea5ee3f83e1ccda6ac44c33a8cc037b5",
    "git_blob": "7830ce49ab5fa8c7102c731bfed149382ce6cecb"
  },
  "CHECK_INPUT.json": {
    "bytes": 387445,
    "sha256": "eaf905dae14fc19242096f3f44d43631210cbaec0cf2465bc67c72c3950841d5",
    "git_blob": "89b8fefb49474f5e7a367b2b9587f8e4a98bfe2f"
  },
  "SOURCE_ARCHIVE.json": {
    "bytes": 286863,
    "sha256": "14840c737ecca15c9dffb64cc202d66371b04494666cc4983950a3414dc37331",
    "git_blob": "d7a9ab53b361456681d6fba465503e7abbddf2ac"
  },
  "ENDPOINTS.json": {
    "bytes": 24638,
    "sha256": "05cd2c26b3c6fb14acd3a0d40f4a6ae0e1556a811909e5fb0bc7a3d9582af59e",
    "git_blob": "1ddbabccdecc696897477b488fb64666bb2708ce"
  },
  "IMPORT_CONTEXT.json": {
    "bytes": 12902,
    "sha256": "bdeba008f19c90c9434f3d9a1551c69376400e3b6cb804e7b79905907ec2b01c",
    "git_blob": "508fe67717bef4473248a6255e7cc136bda4a346"
  },
  "INACTIVE_HANDOFF.json": {
    "bytes": 48095,
    "sha256": "fef5f99541492b876939a097d5f3510ed0d8997f1f207e8a707402fc571ecc37",
    "git_blob": "d52d113cf1c9bfc8b5719b86dc1da26bf7dc3ece"
  },
  "PACKAGING_REPORT.json": {
    "bytes": 249739,
    "sha256": "06c15280ca0dda95e76de22ad7d56d3e0f28c414ef9449b6be54fcb6fb176e39",
    "git_blob": "caba5c8950c4cc0a29574782f22e649896fa5d28"
  }
};
const bundle=path.resolve(process.argv[2]||path.dirname(fileURLToPath(import.meta.url)));
const output=path.resolve(process.argv[3]||path.join(bundle,"reproduced-inactive-future88"));
function pin(raw){
 const b=Buffer.from(raw,"utf8");
 return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
 git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
function exactPin(raw,p,label){
 const q=pin(raw);
 for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" identity "+k);
}
const files={};
for(const[file,p]of Object.entries(expected)){
 const raw=await readFile(path.join(bundle,file),"utf8");exactPin(raw,p,file);files[file]=raw;
}
const build=new Function(files["BUILD.js"]+"\nreturn buildInactiveFuture88;")();
const products=build(JSON.parse(files["BUILD_INPUT.json"]));
const mappings={archive:"SOURCE_ARCHIVE.json",endpoints:"ENDPOINTS.json",imports:"IMPORT_CONTEXT.json",handoff:"INACTIVE_HANDOFF.json"};
for(const[k,file]of Object.entries(mappings)){
 if(products[k]!==files[file])throw Error("Whole packaging output mismatch "+file);
 exactPin(products[k],expected[file],file);
}
const check=new Function(files["CHECK.js"]+"\nreturn checkInactiveFuture88;")();
const report=check(files["BUILD_INPUT.json"],JSON.parse(files["CHECK_INPUT.json"]));
const reportRaw=JSON.stringify(report,null,2)+"\n";
if(reportRaw!==files["PACKAGING_REPORT.json"]||report.status!=="PASS_INACTIVE_PACKAGING_ONLY")throw Error("Whole packaging report mismatch");
await mkdir(output,{recursive:true});
for(const[k,file]of Object.entries(mappings))await writeFile(path.join(output,file),products[k],"utf8");
await writeFile(path.join(output,"PACKAGING_REPORT.json"),reportRaw,"utf8");
const archive=JSON.parse(products.archive);
for(const f of [...archive.candidate_files,...archive.context_source_references,...archive.historical_sources_outside_candidate_work_tree]){
 const dest=path.resolve(output,f.path);
 if(!dest.startsWith(output+path.sep))throw Error("Preparation output path");
 exactPin(f.raw,f.pin,f.path);
 await mkdir(path.dirname(dest),{recursive:true});await writeFile(dest,f.raw,"utf8");
}
console.log(JSON.stringify({
 status:"EXACT_INACTIVE_FUTURE88_PREPARATION_REPRODUCED",
 checks:report.check_count,findings:report.finding_count,
 source:report.candidate_source,audit:report.candidate_audit,
 output,native:0,activation:null,claim:null,run:null,cost:null,target_objects:null,
 required_owner:"365 same-scope queue/attempt/charge reconciliation before candidate selection"
},null,2));
