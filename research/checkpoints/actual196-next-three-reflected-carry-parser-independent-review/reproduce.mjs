#!/usr/bin/env node
import fs from "node:fs";
import {createRequire} from "node:module";
const require = createRequire(import.meta.url);
const read = name => fs.readFileSync(new URL("./"+name,import.meta.url),"utf8");
const manifest = JSON.parse(read("INPUTS_MANIFEST.json"));
const names = ["INPUTS_MANIFEST.json",manifest.metadata_file,...manifest.parts.map(p=>p.path),"hash_runtime.cjs","check_parser.cjs","check_report.cjs","PARSER_REVIEW.json","CHECKS.json","REPORT_CHECKS.json"];
const files = Object.fromEntries(names.map(name=>[name,read(name)]));
const result = require("./run_returned_review.cjs").reproduceReturned(files);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
