const fs=require("node:fs");
const code=fs.readFileSync(process.argv[2],"utf8");
const input=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
process.stdout.write(JSON.stringify(new Function(code+"return advanceOneFourFiveFourteen15;")()(input))+"\n");
