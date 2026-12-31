#!/usr/bin/env node
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const base = __dirname;
const inputs = JSON.parse(fs.readFileSync(path.join(base, "complete_inputs.json"), "utf8"));
const hash = new Function(inputs.utilities.hash.body)();
const declaration = new Function("return " + inputs.utilities.declaration.body)();
const review = new Function("return " + fs.readFileSync(path.join(base, "independent_checker.js"), "utf8"))();
const result = review(inputs, hash, declaration);
const text = JSON.stringify(result, null, 2) + "\n";
const expected = fs.readFileSync(path.join(base, "actual_results.json"), "utf8");
if (text !== expected) throw new Error("The reproduced result does not equal the preserved complete result.");
process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed,status:result.status}) + "\n");
process.exitCode = result.failed ? 1 : 0;
