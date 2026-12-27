"use strict";
const fs = require("node:fs");
const path = require("node:path");
const packet = path.resolve(process.argv[2] || ".");
const output = process.argv[3];
if (!output) throw new Error("Usage: node AUTHOR_REPRODUCE_DATA.cjs PACKET REPORT.json");
const read = p => {
  if (path.isAbsolute(p) || p.split("/").includes("..")) throw new Error("Non-packet path");
  return fs.readFileSync(path.join(packet, p), "utf8");
};
const recipe = JSON.parse(read("AUTHOR_DATA_INPUT_RECIPE.json"));
const H = eval(read(recipe.helper) + "\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const verify = eval(read(recipe.checker) + "\nverifyTwentiethMiddlePacket");
const files = {};
for (const p of recipe.paths) files[p] = read(p);
const result = verify(files, H);
fs.writeFileSync(output, H.canon(result) + "\n");
process.stdout.write(JSON.stringify({status:result.status,check_count:result.check_count,failed:result.failed.length}) + "\n");
if (result.failed.length) process.exitCode = 1;
