import fs from "node:fs";
const I=JSON.parse(fs.readFileSync(new URL("./complete_inputs.json",import.meta.url),"utf8"));
for(const k of ["plan","origin","author_packet","apis"])I[k].data=JSON.parse(I[k].body);
const sha=new Function(I.integrity.body+";return sha256;")();
const code=fs.readFileSync(new URL("./peer_check.js",import.meta.url),"utf8");
const R=new Function(code+";return review;")()(I,sha);
console.log(JSON.stringify(R,null,2));
if(R.failures.length)process.exitCode=1;
