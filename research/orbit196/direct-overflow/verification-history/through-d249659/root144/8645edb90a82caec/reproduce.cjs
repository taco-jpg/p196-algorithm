"use strict";
const fs = require("fs");
const { review } = require("./review.js");
const inputs = JSON.parse(fs.readFileSync("complete_inputs.json", "utf8"));
const expected = fs.readFileSync("actual_checks.json", "utf8");
const actual = JSON.stringify(review(inputs), null, 2) + "\n";
if (actual !== expected) throw new Error("Exact static review reproduction differs");
process.stdout.write(actual);
