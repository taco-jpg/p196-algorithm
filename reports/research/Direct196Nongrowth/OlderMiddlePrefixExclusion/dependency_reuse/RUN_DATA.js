const fs=require("fs");
const {verifyOlderForksAvailability}=require("./CHECKER.js");
const input=JSON.parse(fs.readFileSync("INPUTS.json","utf8"));
const output=JSON.stringify(verifyOlderForksAvailability(input),null,2)+"\n";
const expected=fs.readFileSync("REPORT.json","utf8");
if(output!==expected)throw Error("Complete report mismatch");
fs.writeFileSync("DATA_REPLAY.json",output);
console.log(JSON.stringify({status:"PASS_DATA_ONLY",bytes:Buffer.byteLength(output)}));
