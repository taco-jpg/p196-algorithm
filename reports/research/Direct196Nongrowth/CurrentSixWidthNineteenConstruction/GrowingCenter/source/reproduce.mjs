import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const input=JSON.parse(read("BUILD_INPUTS.json"));
const built=new Function(read("build_packet.js"))()(input);
const context={parent_peer_raw:read("context/PARENT_INDEPENDENT_REVIEW.json"),six_peer_raw:read("context/SIX_RANK_INDEPENDENT_REVIEW.json")};
const report=new Function(read("check_packet.js"))()(input,built,context);
const outputs={
  genericSource:input.generic.module.split(".").at(-1),
  actualSource:input.actual.module.split(".").at(-1)
};
const expected={
  genericSource:"generic/"+outputs.genericSource+".lean.txt",genericAudit:"generic/ImportedAudit.lean.txt",
  actualSource:"actual/"+outputs.actualSource+".lean.txt",actualAudit:"actual/ImportedAudit.lean.txt",
  genericMetadataRaw:"generic/ENDPOINTS.json",actualMetadataRaw:"actual/ENDPOINTS.json"
};
for(const [key,path] of Object.entries(expected))if(built[key]!==read(path))throw Error("Whole output differs: "+path);
if(JSON.stringify(report,null,2)+"\n"!==read("AUTHOR_CHECKS.json"))throw Error("Whole author report differs");
const manifest=JSON.parse(read("REPRODUCTION.json"));
const H=new Function(read("build_packet.js").split("\nreturn function buildGrowingCenter")[0]+"\nreturn H;")();
for(const [path,pin] of Object.entries(manifest.exact_input_files)){
  const current=H.textPin(read(path));
  if(JSON.stringify(current)!==JSON.stringify(pin))throw Error("File pin differs: "+path);
}
process.stdout.write(JSON.stringify({status:"PASS",checks:report.passed,findings:report.findings_count,whole_report_byte_equal:true,native:0})+"\n");
