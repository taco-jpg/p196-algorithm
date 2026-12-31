import fs from "node:fs";
const I=JSON.parse(fs.readFileSync(new URL("./complete_inputs.json",import.meta.url),"utf8"));
for(const k of ["plan","old124","reviewed71512","cp162_config","cp162_original_plan","cp162_accepted_index","terminal_outcome","balance_outcome","author_packet"])I[k].data=JSON.parse(I[k].body);
const sha256=new Function(I.integrity_utility.body+";return sha256;")();
const code=fs.readFileSync(new URL("./peer_check.js",import.meta.url),"utf8");
const R=new Function(code+";return review;")()(I,sha256);
fs.writeFileSync(new URL("./reproduced_result.json",import.meta.url),JSON.stringify(R,null,2)+"\n");
console.log(JSON.stringify({status:R.status,passed:R.passed,failures:R.failures}));
if(R.failures.length)process.exitCode=1;
