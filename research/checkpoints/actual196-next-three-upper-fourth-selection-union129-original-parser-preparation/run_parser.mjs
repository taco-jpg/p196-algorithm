#!/usr/bin/env node
// Root-only local application to one already saved original. No network/native work.
import fs from "node:fs";
import {createRequire} from "node:module";
const require = createRequire(import.meta.url);
const {verifyNextThreeUpperFourthNativeTranscript} = require("./native_transcript_parser.cjs");
const {U} = require("./hash_runtime.cjs");
const args = process.argv.slice(2);
if (args.length !== 3) throw Error("Usage: node run_parser.mjs ACTUAL_INPUT.json SAVED_ORIGINAL.log NEW_RESULT.json");
const decode = path => new TextDecoder("utf-8",{fatal:true}).decode(fs.readFileSync(path));
const input = JSON.parse(decode(args[0]));
if (input.log !== null && input.log !== undefined) throw Error("Use the separately saved original file, not an embedded log");
input.log = decode(args[1]);
const result = verifyNextThreeUpperFourthNativeTranscript(input,decode(new URL("./STATIC_INPUTS.json",import.meta.url)),U);
fs.writeFileSync(args[2],JSON.stringify(result,null,2)+"\n",{encoding:"utf8",flag:"wx"});
process.stdout.write(JSON.stringify({
  status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,
  accepted_module_count:result.accepted_module_count,
  accepted_endpoint_count:result.accepted_endpoint_count,partition:result.partition
})+"\n");
if (!result.transcript_valid) process.exitCode = 1;
