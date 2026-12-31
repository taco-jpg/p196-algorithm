import fs from "node:fs";
const code=fs.readFileSync(new URL("review.js",import.meta.url),"utf8");
const input=JSON.parse(fs.readFileSync(new URL("inputs.json",import.meta.url),"utf8"));
const result=new Function(code+";return review;")()(input);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;
