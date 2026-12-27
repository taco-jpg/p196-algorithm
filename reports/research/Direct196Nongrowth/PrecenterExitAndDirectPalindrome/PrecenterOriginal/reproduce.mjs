import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]??".");
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const R=JSON.parse(read("REPRODUCTION.json"));
for(const f of R.required_inputs){const p=pin(read(f.path));if(p.bytes!==f.bytes||p.sha256!==f.sha256||p.git_blob!==f.git_blob)throw Error("Input mismatch "+f.path);}
const I=JSON.parse(read("BUILD_INPUTS.json")),B=read("build_source.js");
const FI=JSON.parse(I.frame_builder_input_raw),FB=I.frame_builder_raw;
const frameRun=()=>new Function("I",FI.hash_and_source_utils_raw+"\n"+FB+"\nreturn buildPrecenterFrames(I);")(FI);
const f1=frameRun(),f2=frameRun();
for(const k of ["source","profiles","report"]){if(f1[k]!==f2[k])throw Error("Finite-window nondeterminism "+k);const wanted=I["frame_"+k+"_raw"];if(f1[k]!==wanted)throw Error("Finite-window whole mismatch "+k);}
const run=()=>new Function("I",I.hash_and_source_utils_raw+"\n"+B+"\nreturn buildPrecenterSource(I);")(I);
const a=run(),b=run();
for(const f of R.outputs){if(a[f.key]!==b[f.key])throw Error("Source nondeterminism "+f.path);const p=pin(a[f.key]);if(p.bytes!==f.bytes||p.sha256!==f.sha256||p.git_blob!==f.git_blob||a[f.key]!==read(f.path))throw Error("Output mismatch "+f.path);}
process.stdout.write(JSON.stringify({status:"PASS_DATA_REPRODUCTION_ONLY",two_complete_frame_outputs_equal:true,two_complete_source_outputs_equal:true,finite_checks:JSON.parse(f1.report).checks.length,source_checks:JSON.parse(a.report).checks.length,native:false},null,2)+"\n");
