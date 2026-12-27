import fs from "node:fs/promises";
import path from "node:path";
const [packet,output,mode="independent"]=process.argv.slice(2);
if(!packet||!output||!["independent","author"].includes(mode))throw Error("Usage: node REPRODUCE_SOURCE_REVIEW.mjs PACKET OUTPUT_JSON [independent|author]");
const read=p=>fs.readFile(path.join(packet,p),"utf8");
const recipe=JSON.parse(await read("INDEPENDENT_DATA_INPUT_RECIPE.json")),files={};
for(const row of recipe.files)files[row.file]=await read(row.stored_file);
const helpers=await read("INDEPENDENT_HASH_HELPERS.js");
const H=Function(helpers+"\nreturn {fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree};")();
let report,expected;
if(mode==="independent"){
  const metadata=JSON.parse(await read(recipe.metadata.file));
  const verify=Function(await read(recipe.checker)+"\nreturn verifyCase38Independent;")();
  report=verify({files,metadata},H);expected=await read(recipe.expected_report.file);
}else{
  const ar=JSON.parse(files["AUTHOR_DATA_INPUT_RECIPE.json"]),ordered={};
  for(const row of ar.inputs)ordered[row.file]=files[row.file];
  ordered["AUTHOR_DATA_INPUT_RECIPE.json"]=files["AUTHOR_DATA_INPUT_RECIPE.json"];
  const verify=Function(files["AUTHOR_DATA_CHECKER.js"]+"\nreturn verifyCase38LowCarryPacket;")();
  report=verify(ordered,H);expected=files["AUTHOR_DATA_CHECKS.json"];
}
const body=JSON.stringify(report,null,2)+"\n";
if(report.failed!==0||body!==expected)throw Error("Exact whole-report reproduction failed");
await fs.writeFile(output,body,"utf8");
console.log(JSON.stringify({mode,status:report.status,checks:report.check_count,exact_report:true,pin:H.fingerprint(body)}));

