const fs = require("fs"), crypto = require("crypto");
const I=JSON.parse(fs.readFileSync("complete_inputs.json","utf8"));
const SHA=s=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
const result=new Function("I","SHA",fs.readFileSync("distinct_check.js","utf8"))(I,SHA);
process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
