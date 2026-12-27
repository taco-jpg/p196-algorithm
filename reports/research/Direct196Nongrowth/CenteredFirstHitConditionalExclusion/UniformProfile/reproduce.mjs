import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=path.resolve(process.argv[2]??".");
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const R=JSON.parse(read("REPRODUCTION.json"));
for(const f of R.required_inputs){
 const got=pin(read(f.path));
 if(got.bytes!==f.bytes||got.sha256!==f.sha256||got.git_blob!==f.git_blob)throw Error("Input mismatch: "+f.path);
}
const I=JSON.parse(read("BUILD_INPUTS.json")),code=read("build_source.js");
const execute=()=>new Function("I",I.hash_and_source_utils_raw+"\n"+code+"\nreturn buildUniformCenter(I);")(I);
const a=execute(),b=execute();
const checked=[];
for(const f of R.outputs){
 if(a[f.key]!==b[f.key])throw Error("Nondeterministic output: "+f.path);
 const actual=pin(a[f.key]);
 if(actual.bytes!==f.bytes||actual.sha256!==f.sha256||actual.git_blob!==f.git_blob)throw Error("Output pin mismatch: "+f.path);
 if(a[f.key]!==read(f.path))throw Error("Whole saved output mismatch: "+f.path);
 checked.push({path:f.path,...actual});
}
const review=JSON.parse(a.report);
process.stdout.write(JSON.stringify({status:"PASS_DATA_REPRODUCTION_ONLY",two_complete_outputs_equal:true,checks:review.checks.length,findings:review.findings.length,outputs:checked,native:false},null,2)+"\n");
