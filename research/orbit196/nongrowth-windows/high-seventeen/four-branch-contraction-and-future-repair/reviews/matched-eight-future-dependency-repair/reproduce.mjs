import fs from "node:fs";
const code=fs.readFileSync(new URL("./CHECKER.js",import.meta.url),"utf8");
const input=JSON.parse(fs.readFileSync(new URL("./INPUT.json",import.meta.url),"utf8"));
const report=new Function("input",code)(input);
const expected=fs.readFileSync(new URL("./REPORT.json",import.meta.url),"utf8");
const actual=JSON.stringify(report,null,2)+"\n";
if(actual!==expected)throw new Error("Whole report mismatch");
process.stdout.write(actual);
