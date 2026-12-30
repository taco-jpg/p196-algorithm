const fs=require("node:fs");
const input=JSON.parse(fs.readFileSync("PEER_INPUT.json","utf8"));
const code=fs.readFileSync("PEER_CHECKER.js","utf8");
const report=new Function(code+"return reviewSupport239;")()(input);
process.stdout.write(JSON.stringify(report,null,2)+"\n");
