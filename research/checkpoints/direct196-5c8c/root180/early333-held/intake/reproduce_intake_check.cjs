const fs = require("node:fs");
const dir = process.argv[2] || ".";
const read = n => fs.readFileSync(dir + "/" + n, "utf8");
const H = new Function(read("hash_tools.js"))();
const input = JSON.parse(read("intake_inputs.json"));
const result = new Function("I", "H", read("intake_check.js"))(input, H);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
process.exitCode = result.failed ? 1 : 0;
