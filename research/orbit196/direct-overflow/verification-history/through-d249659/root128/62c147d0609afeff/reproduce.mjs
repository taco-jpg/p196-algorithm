import fs from "node:fs";
import crypto from "node:crypto";
const I=JSON.parse(fs.readFileSync("complete_inputs.json","utf8"));
const code=fs.readFileSync("review.js","utf8");
const SHA=s=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
const result=new Function("I","SHA",code)(I,SHA);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.failed?1:0;
