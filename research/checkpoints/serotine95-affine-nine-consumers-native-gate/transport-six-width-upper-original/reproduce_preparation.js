const fs = require("fs");
const path = require("path");
const here = __dirname;
const read = name => fs.readFileSync(path.join(here, name), "utf8");
const D = Function(read("streaming_digests.js")+";return makeStreamingDigests();")();
const H = Function("D", read("hash_text.js")+";return hashText;")(D);
const P = Function(read("python_region_parser.js")+";return pythonRegions;")();
const L = Function(read("lean_declarations.js")+";return declarations;")();
const G = Function(read("derive_member_inventory.js")+";return deriveSixProfileInventory;")();
const build = Function(read("build_preparation.js")+";return buildSixWidthUpperArchive;")();
const input = JSON.parse(read("inputs/CONSTRUCTION_INPUTS.json"));
const result = build(input,H,P,L,G);
const mismatches = Object.entries(result.files).filter(([name,body])=>read(name)!==body).map(([name])=>name);
const failed = result.checks.filter(x=>x.status!=="PASS");
const report = {status:!mismatches.length&&!failed.length?"PASS":"FAIL",generated_files:Object.keys(result.files).length,checks_passed:result.checks.length-failed.length,checks_failed:failed.length,mismatches,operations:input.operations};
process.stdout.write(JSON.stringify(report,null,2)+"\n");
if(mismatches.length||failed.length)process.exitCode=1;

