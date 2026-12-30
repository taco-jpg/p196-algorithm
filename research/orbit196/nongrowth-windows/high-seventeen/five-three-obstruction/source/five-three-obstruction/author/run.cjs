const fs=require("node:fs");
const code=fs.readFileSync(process.argv[2],"utf8");
const input=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
process.stdout.write(new Function(code+"return reviewOneFourFiveThree;")()(input));
