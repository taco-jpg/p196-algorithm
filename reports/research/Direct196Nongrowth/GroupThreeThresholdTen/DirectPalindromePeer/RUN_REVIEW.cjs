"use strict";
// DATA only. Does not invoke Lean or modify repository refs.
const fs = require("node:fs");
const [inputPath, checkerPath] = process.argv.slice(2);
if (!inputPath || !checkerPath) throw new Error("usage: node RUN_REVIEW.cjs INPUTS.json CHECKER.js");
const input = JSON.parse(fs.readFileSync(inputPath, "utf8"));
const review = new Function(fs.readFileSync(checkerPath, "utf8") + ";return review;")();
process.stdout.write(JSON.stringify(review(input), null, 2) + "\n");
