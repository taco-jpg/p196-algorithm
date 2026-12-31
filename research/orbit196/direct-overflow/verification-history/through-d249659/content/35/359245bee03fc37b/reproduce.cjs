"use strict";
const fs = require("fs");
const review = require("./checker.cjs");
const inputs = JSON.parse(fs.readFileSync("./inputs.json", "utf8"));
const result = review(inputs);
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
process.exitCode = result.failed ? 1 : 0;
