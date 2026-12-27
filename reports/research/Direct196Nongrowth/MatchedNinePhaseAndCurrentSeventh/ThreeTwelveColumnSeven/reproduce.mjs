import { readFile } from "node:fs/promises";
import { createHash } from "node:crypto";
import { resolve } from "node:path";
const root=resolve(process.argv[2]||".");
const expected=[
  {
    "path": "ResidualThirdThreeTwelveColumnSeven.lean.txt",
    "bytes": 13648,
    "sha256": "f2c8c35195afa8a2457d59ca6a7f499863bd25f556f2fb20ca9050bfb76b1830",
    "git_blob": "d07a2e619f05f4407cc2c0761945e8255f0ca8eb"
  },
  {
    "path": "GenericImportedAudit.lean.txt",
    "bytes": 2421,
    "sha256": "92035da7842768620222731880a707e005283f522d510fab67aec84810745ff4",
    "git_blob": "15d4996c75bafb2bb679188ad62a8c6144beb781"
  },
  {
    "path": "ResidualThirdThreeTwelveContinuation.lean.txt",
    "bytes": 5718,
    "sha256": "4f2671cbd16e7871cb0cce09a29f2d3849252a89b80d508cd8194631ec4230a3",
    "git_blob": "f9935f665779bd79d1359c3203a951c4bc4c7d56"
  },
  {
    "path": "ContinuationImportedAudit.lean.txt",
    "bytes": 6498,
    "sha256": "a4c3f542020ec2e0c7c87b26695a132801f6ae1865206e35751972fecd8b16b2",
    "git_blob": "002e82a963c6cb25611b1db40cdfe2d0cdc643d3"
  },
  {
    "path": "ENDPOINTS.json",
    "bytes": 12798,
    "sha256": "24c3848b4804f6798a05b94577b4a9409e5addd9fb006fd62259e3f789cf1772",
    "git_blob": "7ba2e951712475a1b9de127e80f6d7fa8f64b5aa"
  },
  {
    "path": "COPIED_HELPERS.json",
    "bytes": 7327,
    "sha256": "1d9c73df4f24154d51b5896974564c21ed525780284d7a9a95f1c4e9370900e2",
    "git_blob": "6ca7f42a2fe497c02352f6b893a1656a6dd6ad8e"
  },
  {
    "path": "PARENT_INVERSE.json",
    "bytes": 8066,
    "sha256": "4104b6d90ccfe60c7c7a7f7b5c0da6714fa67b23b76dc005919cc050496d1f81",
    "git_blob": "c97b1b260f46b2b0d8601087b7e6b65b12af6f56"
  },
  {
    "path": "PROOF.md",
    "bytes": 2404,
    "sha256": "d6cb019e0e44d7d8ca5196c11bafb3c19795dd946afd407a215d838b1153c0d7",
    "git_blob": "f176ebae099b9d9e6fc6114715d1edf64689e345"
  },
  {
    "path": "author/BUILD.js",
    "bytes": 14336,
    "sha256": "68781342d1bb5f7ce0de26914f070b0feb56409dbdcededbb4e87fdf137e08cf",
    "git_blob": "d02f909665ddcefd233a11053542f3e05fc005c0"
  },
  {
    "path": "author/BUILD_INPUTS.json",
    "bytes": 782767,
    "sha256": "ef6a09e3244ae1dbde031e46e8f56f962ab4ba7df25f3b550bb90f697c3c890b",
    "git_blob": "f64904cb3e1711774691d328b7142d689bffc7b5"
  },
  {
    "path": "author/CHECK.js",
    "bytes": 19539,
    "sha256": "24eb0b3b258df9c282e309fb9ede07fb9a35dcc4de57eae540f4b7edc9c98c52",
    "git_blob": "51916111bf10703efbfb3899b6fc1bccfcd5ccf6"
  },
  {
    "path": "author/INPUTS.json",
    "bytes": 923983,
    "sha256": "6140614be5d50037397e03a4732647b600cb7e48597c655548a1ffac1ea64263",
    "git_blob": "e81f26026d7c4c3ed3bb6cc8a8bda82349ede3d7"
  },
  {
    "path": "author/REPORT.json",
    "bytes": 160781,
    "sha256": "581a77537a3dcaa555ee619d89eb6defd5f002aed290f87979544841b06e0c70",
    "git_blob": "518de819d0ea13a1ea55d57922c2e0d7e94c3609"
  },
  {
    "path": "author/HISTORY.json",
    "bytes": 2637,
    "sha256": "fc437ba685ef7fde6f164407b87434c3404ca201d3e88c4209c494e6c98291f4",
    "git_blob": "ff4798420a3e22c34f3f39042475baab3c1a59f0"
  },
  {
    "path": "author/EXECUTION.json",
    "bytes": 3218,
    "sha256": "c812d3b74d3f04bc66add255797b762a041f241623aef8cd44180f09a4d85680",
    "git_blob": "e8e429cfcfeafc12fd809bd93680d4fe4edc2bd0"
  },
  {
    "path": "data/PROGRAM.js",
    "bytes": 11075,
    "sha256": "aef9ceb74f1bec507a89079c0c1f2deec117cac4099abffbf988ce1c28b8ad17",
    "git_blob": "a04ddf0b56c054ec7307f425922869ca2fed88f2"
  },
  {
    "path": "data/INPUTS.json",
    "bytes": 980445,
    "sha256": "4219fe8ad083689781af36164dc864f7f520d0d729f8d26301d0e29249efe041",
    "git_blob": "5507e298f99b391865f0902356a69739ac888d10"
  },
  {
    "path": "data/REPORT.json",
    "bytes": 83818,
    "sha256": "7d312b57488a1a546d7463de77aa19caef9efbb96955b746cae29765e409949e",
    "git_blob": "0c22a46bd2704fa1acc329d3193b4875f7df8f34"
  },
  {
    "path": "data/REPRODUCTION.json",
    "bytes": 1486,
    "sha256": "0d1ae16ea5718a0f4fc8735b9dc746fe04072a2efbebe489e25449e6d6458817",
    "git_blob": "755d981f8bdbb1a17c764cda6b1a24f11065d044"
  },
  {
    "path": "history/BUILD_1.js",
    "bytes": 14171,
    "sha256": "2ebc4399a969b7591acfe78b529afa108cba68aa18da16f0d07401aa14358445",
    "git_blob": "e543029530abcc081a6d83f86cd6c0efd09e01e6"
  },
  {
    "path": "history/BUILD_2.js",
    "bytes": 14161,
    "sha256": "f7246641ab861c5671c61ae9ad66ae2239ddc46634da44687e768e255b6508ef",
    "git_blob": "237bf045e48bad25ab3b3e2040cb96767c463233"
  }
];
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};}
const bodies={};
for(const e of expected){const raw=await readFile(resolve(root,e.path),"utf8"),p=pin(raw);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==e[k])throw Error(e.path+" "+k+" differs");bodies[e.path]=raw;}
const generated=new Function("input",bodies["author/BUILD.js"])(JSON.parse(bodies["author/BUILD_INPUTS.json"]));
for(const [name,raw] of Object.entries(generated.outputs))if(raw!==bodies[name])throw Error("Generated output differs: "+name);
const report=new Function("input",bodies["author/CHECK.js"])(JSON.parse(bodies["author/INPUTS.json"]));
const actual=JSON.stringify(report,null,2)+"\n";
if(actual!==bodies["author/REPORT.json"])throw Error("Complete author report differs");
process.stdout.write(JSON.stringify({status:"PASS_EIGHT_OUTPUTS_AND_WHOLE_REPORT_EXACT",checks:report.passed,findings:report.findings.length,outputs:Object.keys(generated.outputs).length,report:pin(actual),native:0},null,2)+"\n");
