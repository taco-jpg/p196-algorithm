const fs=require("fs"),path=require("path");
const packet=process.argv[2],output=process.argv[3];if(!packet||!output)throw Error("Usage: node REPRODUCE_REVIEW.cjs PACKET REPORT.json");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8"),recipe=JSON.parse(read("INPUT_RECIPE.json"));
const H=Function(read(recipe.helper)+"\nreturn {fingerprint,canon,utf8};")(),files=Object.fromEntries(recipe.inputs.map(r=>[r.path,read(r.path)]));
const evidence=JSON.parse(read(recipe.evidence));
const verify=Function(read(recipe.checker)+"\nreturn verifyIncoming21RepairReview;")();
fs.writeFileSync(output,JSON.stringify(verify(files,evidence,H),null,2)+"\n");
