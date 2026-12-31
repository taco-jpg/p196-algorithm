"use strict";
const fs = require("fs");
const check = require("./checker.cjs");
const result = check(JSON.parse(fs.readFileSync("./inputs.json", "utf8")));
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
process.exitCode = result.failed ? 1 : 0;
