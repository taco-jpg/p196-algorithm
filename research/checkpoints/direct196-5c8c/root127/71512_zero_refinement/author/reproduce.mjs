import fs from "node:fs";
const I=JSON.parse(fs.readFileSync(new URL("./complete_inputs.json",import.meta.url),"utf8"));
I.plan.data=JSON.parse(I.plan.body);for(const p of I.originalPlans)p.data=JSON.parse(p.body);
const sha=new Function(I.integrity.body+";return sha256;")();
const code=fs.readFileSync(new URL("./author_check.js",import.meta.url),"utf8");
const R=new Function(code+";return check;")()(I,sha);console.log(JSON.stringify(R,null,2));if(R.failures.length)process.exitCode=1;
