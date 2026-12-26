"use strict";
const fs=require("fs"),path=require("path");
const root=__dirname,read=n=>fs.readFileSync(path.join(root,n),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
function pin(t){const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);const git_blob=G.finish(h);return{bytes:b.length,sha256:U.sha256(b),git_blob,git_blob_sha1:git_blob};}
const manifest=JSON.parse(read("CONSTRUCTION_INPUT_MANIFEST.json"));
const texts=manifest.parts.map(p=>{const s=read(p.path),q=pin(s);if(q.bytes!==p.bytes||q.sha256!==p.sha256||q.git_blob!==p.git_blob)throw Error("Input identity "+p.path);return s;});
const serial=texts.join(""),whole=pin(serial);if(JSON.stringify(whole)!==JSON.stringify(manifest.whole))throw Error("Whole input identity");
const input=JSON.parse(serial);
const regions=new Function(read("python_region_parser.js")+"\nreturn pythonRegions;")();
const declarations=new Function(read("lean_declarations.js")+"\nreturn declarations;")();
const derive=new Function(read("derive_member_inventory.js")+"\nreturn deriveSixProfileInventory;")();
const build=new Function(read("build_preparation.js")+"\nreturn buildSixProfilesArchive;")();
const result=build(input,U,G,regions,declarations,derive);
if(result.checks.some(c=>c.status!=="PASS"))throw Error(JSON.stringify(result.checks.filter(c=>c.status!=="PASS")));
const expected=JSON.parse(read("CORE_FILE_PINS.json"));
for(const[n,s]of Object.entries(result.files))if(JSON.stringify(pin(s))!==JSON.stringify(expected.files[n]))throw Error("Constructed core file differs "+n);
process.stdout.write(JSON.stringify({status:"PURE_TEXT_METADATA_REPRODUCTION_PASS",checks_passed:result.checks.length,checks_failed:0,constructed_files:Object.keys(result.files).length,production_invocations:0,original_requests:0,proof_commands:0})+"\n");
