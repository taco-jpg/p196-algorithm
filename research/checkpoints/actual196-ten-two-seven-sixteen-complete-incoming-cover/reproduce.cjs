"use strict";
const fs=require("node:fs"),path=require("node:path");
const read=p=>fs.readFileSync(path.join(__dirname,p),"utf8");
const {H}=require("./hash_runtime.cjs"),{checkTenTwoIncomingCover}=require("./check_source.cjs");
const input={...JSON.parse(read("DONOR_INPUTS.json")),source:read("sources/TenTwoSevenSixteenIncomingCover.lean.txt"),audit:read("sources/ImportedAudit.lean.txt"),inventory:JSON.parse(read("TYPE_INVENTORY.json")),inherited:JSON.parse(read("HELPER_PROVENANCE.json")).literal_complete_declarations};
const result=checkTenTwoIncomingCover(input,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.failed)process.exitCode=1;
