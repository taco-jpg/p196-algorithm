// Metadata/source reproduction only. This does not invoke Lean or acquire objects.
const fs=require("fs");
const I=JSON.parse(fs.readFileSync("inputs.json","utf8"));
const code=fs.readFileSync("author_check.js","utf8");
const H=new Function(I.utilities.hash.body)();
const D=new Function("return "+I.utilities.declaration.body)();
const result=new Function("I","H","D",code)(I,H,D);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;
