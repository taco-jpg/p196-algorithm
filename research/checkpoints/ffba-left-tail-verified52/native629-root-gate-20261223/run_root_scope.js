const fs=require("node:fs"),path=require("node:path");
const root="/workspace/scratch/ffba608bf883/ffba_recovery91";
const H=new Function(fs.readFileSync(path.join(__dirname,"hash_and_scan.js"),"utf8")+";return {sha256,utf8,gitBlobOfText,inspectLeanSource};")();
function exact(p,sha){const s=fs.readFileSync(path.join(root,p),"utf8");if(H.sha256(s)!==sha)throw Error("Input identity: "+p);return s;}
const current=exact("native629_ancestry61/COMPLETE_RECOVERY_MAP.json","3b36b2848107fed0eeefb1144938e721cc58dfd92ac93caeaaf864d65d00803d");
const old=exact("native628/COMPLETE_RECOVERY_MAP.json","4c859e6bd977072e3350cbb391f75d582d7bd1fe8c52b268c7624d4dd1613ea0");
const core=exact("native628_original_intake/core628.json","2c40dde80a3452226d334774c4ce4d8ac962e450104249612ebf618f839fa2cb");
const closure=JSON.parse(exact("native629_root_inputs/accepted293_closure.json","c3ba572e4c2874be022e0063fb66b53c5ab7d44a496a2a43ed00cfc6f24b012c"));
const repair=exact("triple_sources_repairf6/RootEightPhaseFortyThreeThreeTripleSources.lean","2bd5d0260f88e7690934cca2d164ca5a6f58c41a1aa124ad3dc2f6a778558555");
const base=JSON.parse(exact("native629_root_inputs/actual_base61_workflow_inventory.json","30ae007c9859bc1198a149c45b2c49fd274674889664c5dbeb39f41eb8d7e2ac"));
const gate=new Function(fs.readFileSync(path.join(__dirname,"validate_root.js"),"utf8")+";return gate629;")();
const result=gate(JSON.parse(current),JSON.parse(old),H,core,closure.pairs,repair,base);
fs.writeFileSync(path.join(__dirname,"root_checks.json"),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({checks:result.checks.length,passed:result.passed,failed:result.failed,scope:result.scope}));
if(result.failed.length)process.exitCode=1;
