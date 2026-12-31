const fs = require("fs");
const input = JSON.parse(fs.readFileSync("INPUTS.json", "utf8"));
const H = new Function(fs.readFileSync("integrity.cjs", "utf8"))();
const result = new Function(fs.readFileSync("verify.cjs", "utf8"))()(input, H);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
if (result.failed) process.exitCode = 1;
