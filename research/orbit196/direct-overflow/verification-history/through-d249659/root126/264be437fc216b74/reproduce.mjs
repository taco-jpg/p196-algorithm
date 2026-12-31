import fs from "node:fs";
const I=JSON.parse(fs.readFileSync(new URL("./author_inputs.json",import.meta.url),"utf8"));
const code=fs.readFileSync(new URL("./author_check.js",import.meta.url),"utf8");
const {createHash}=await import("node:crypto");
const sha=s=>createHash("sha256").update(s,"utf8").digest("hex");
const R=new Function(code+";return check;")()(I,sha);
console.log(JSON.stringify(R,null,2));
if(R.failures.length)process.exitCode=1;
