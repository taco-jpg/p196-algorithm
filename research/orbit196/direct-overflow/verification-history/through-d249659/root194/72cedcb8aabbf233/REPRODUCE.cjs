const fs=require("fs");
const I=JSON.parse(fs.readFileSync("COMPLETE_INPUTS.json","utf8"));
const code=fs.readFileSync("AUTHOR_CHECK.js","utf8");
const result=new Function("I",code)(I);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;
