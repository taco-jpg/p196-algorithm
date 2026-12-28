// Unexecuted reproduction of new packaging only; no native or materializer invocation.
const fs = require("fs");
const path = require("path");
const root = process.argv[2] || ".";
const read = p => fs.readFileSync(path.join(root,p),"utf8");
const {H,U} = new Function(read("tools/sharedHU.js")+";return{H,U};")();
const build = new Function("return "+read("build/BUILDER.js"))();
const built = build(JSON.parse(read("build/INPUT.json")),H,U);
const outputs = {
  dependencyRaw:"DEPENDENCIES.json",sourceArchiveRaw:"SOURCE_ARCHIVE.json",
  commandsRaw:"STAGES.json",ownerBindingsRaw:"OWNER_BINDINGS_TEMPLATE.json",
  materializerRaw:"PREPARE.py",readmeRaw:"README.md"
};
for(const [key,file] of Object.entries(outputs))if(built[key]!==read(file))throw Error(file+" differs");
const checker = new Function("return "+read("checks/CHECKER.js"))();
const report = checker(JSON.parse(read("checks/INPUT.json")),H,U);
if(JSON.stringify(report,null,2)+"\n"!==read("checks/REPORT.json"))throw Error("report differs");
process.stdout.write(JSON.stringify({status:report.status,checks:report.checks,findings:report.findings.length,native:0})+"\n");
