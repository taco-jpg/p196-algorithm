import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath,builderPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!builderPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs AUTHOR_INPUTS.json BUILDER.js AUTHOR_CHECKER.js AUTHOR_REPORT.json REPLAY.json");
const pins={
  "input": {
    "bytes": 583191,
    "sha256": "7ede166371da67dfa47cb66119168b9189e6341f9fc6b2ea770501a7af97058f",
    "git_blob": "19fb238523450534e45458930a22feefd0735db8",
    "created": true,
    "full_readback": true
  },
  "builder": {
    "bytes": 4758,
    "sha256": "33d36cccabf45f7c54d90c78f4b58651598f240381122c163ef33041c060f074",
    "git_blob": "648dae0d2866480a54eec2c7d7eb9b5a73790c61",
    "created": true,
    "full_readback": true
  },
  "checker": {
    "bytes": 18948,
    "sha256": "aa121975fcf7d0db5c1fe6f1fcad1277c180452e64667b6ae05cef39ecf6173e",
    "git_blob": "80a64858d990840a08dc03aa944a3dbadcc08fa7",
    "created": true,
    "full_readback": true
  },
  "report": {
    "bytes": 27262,
    "sha256": "7c044f8df0f3e28d41fdd6a92fdf2bb0d21fc80833744afc44632d7a6b530e33",
    "git_blob": "b8485b7dde510d663caf7ad8e2975a8b4af4d01b",
    "created": true,
    "full_readback": true
  }
};
function verify(path,p){const b=fs.readFileSync(path);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Pin mismatch "+path);if(crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length),Buffer.from([0]),b])).digest("hex")!==p.git_blob)throw Error("Git mismatch "+path);return b.toString("utf8");}
const inputRaw=verify(inputPath,pins.input),builder=verify(builderPath,pins.builder),checker=verify(checkerPath,pins.checker),expected=verify(reportPath,pins.report),input=JSON.parse(inputRaw);
const built=new Function(builder+"\nreturn buildActualX;")()(JSON.parse(input.construction_input.raw));
for(const [name,item] of Object.entries(input.files)){if(built.files[name]!==item.raw)throw Error("Whole output mismatch "+name);}
const report=new Function(checker+"\nreturn reviewActualX;")()(input);const raw=JSON.stringify(report,null,2)+"\n";if(raw!==expected)throw Error("Whole report mismatch");if(report.failed!==0)throw Error("Author checks failed");fs.writeFileSync(outputPath,raw);process.stdout.write(JSON.stringify({passed:report.passed,findings:report.findings_count,whole_outputs_equal:true,whole_report_equal:true,native:0})+"\n");
