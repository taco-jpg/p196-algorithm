// Source/metadata review reproduction only. No Lean, network or object operations.
const fs=require("fs");
const verify=require("./peer_check.cjs");
const I=JSON.parse(fs.readFileSync("peer_inputs.json","utf8"));
const R=verify(I);
process.stdout.write(JSON.stringify(R,null,2)+"\n");
if(R.failed)process.exitCode=1;
