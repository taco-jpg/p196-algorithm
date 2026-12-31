const fs = require("fs");
const I = JSON.parse(fs.readFileSync("COMPLETE_INPUTS.json","utf8"));
const code = fs.readFileSync("INDEPENDENT_CHECK.js","utf8");
const actual = new Function("I",code)(I);
process.stdout.write(JSON.stringify(actual,null,2)+"\n");
if (actual.failed) process.exitCode=1;
