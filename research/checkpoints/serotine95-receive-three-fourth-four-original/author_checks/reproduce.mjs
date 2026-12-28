#!/usr/bin/env node
import fs from "node:fs";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const { run } = require("./run_returned_runner.cjs");
const names = [
  "INPUTS_MANIFEST.json",
  "INPUTS.part01.json",
  "INPUTS.part02.json",
  "INPUTS.part03.json",
  "INPUTS.part04.json",
  "INPUTS.part05.json",
  "INPUTS.part06.json",
  "INPUTS.part07.json",
  "hash_runtime.cjs",
  "check_source.cjs",
  "check_binding.cjs",
  "CHECKS.json",
  "BINDING_CHECKS.json",
  "EXECUTION_EXPECTATIONS.json"
];
const files = Object.fromEntries(names.map(name => [name, fs.readFileSync(new URL(name, import.meta.url), "utf8")]));
const result = run(files);
console.log(JSON.stringify(result, null, 2));
