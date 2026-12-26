#!/usr/bin/env node
// Data-only reproduction: node REPRODUCE.mjs proposal.json [--original-text]
import fs from "node:fs";
const path=process.argv[2];
if(!path)throw new Error("Provide the exact reassembled proposal JSON path.");
const proposal=JSON.parse(fs.readFileSync(path,"utf8"));
const program=proposal.files["reproduction/reproduce.js"].content;
const reproduce=new Function(program+";return reproduceNative15Proposal;")();
const report=reproduce(proposal,{revalidate_original_text:process.argv.includes("--original-text")});
process.stdout.write(JSON.stringify(report,null,2)+"\n");
