const fs=require("node:fs");
const input=JSON.parse(fs.readFileSync("AUTHOR_INPUT.json","utf8"));
const code=fs.readFileSync("CHECKER.js","utf8");
const report=new Function(code+"return checkSevenCorridorInverse;")()(input);
process.stdout.write(JSON.stringify(report,null,2)+"\n");
