import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 475654,
    "sha256": "1bff5ff8e9ddc688f0e0db4e2b8cf94dbbb812c3b7667986df3c29ce0ef4e365",
    "git_blob": "23fab4167bc2a269377b56ead1743de46559ac9a"
  },
  "checker": {
    "bytes": 33924,
    "sha256": "a3cf221ddfb55d706db6a35153283a637ef2f120cfefc9ace72976ece7654762",
    "git_blob": "6ff8b77e057368256c8e7c61a3c6216f1c2308bf"
  },
  "report": {
    "bytes": 172091,
    "sha256": "1fd371fcc8d56603b70edb42d3035c6721aef02c57555279070ef206821a4e72",
    "git_blob": "52260b3054b02dc93d417b57ee81caf367ac582c"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high_seventh_physical_actual.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewHighSeventhPhysicalActual;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
