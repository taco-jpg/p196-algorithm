const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const dir=path.resolve(process.argv[2]||__dirname);
const output=path.resolve(process.argv[3]||path.join(dir,"../growing_seventeen_zero_prefix_room_native_input"));
const builder=fs.readFileSync(path.join(dir,"build_adapters.js"),"utf8");
const inputRaw=fs.readFileSync(path.join(dir,"INPUTS.json"),"utf8");
const built=new Function(builder)()(JSON.parse(inputRaw));
const report=JSON.stringify(built.report,null,2)+"\n";
if(report!==fs.readFileSync(path.join(dir,"DATA_REVIEW.json"),"utf8"))throw Error("Adapter report differs");
function pin(s){const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
const outputs={};
for(const [p,s] of Object.entries(built.files)){const actual=fs.readFileSync(path.join(output,p),"utf8");if(actual!==s)throw Error("Adapter output mismatch "+p);outputs[p]=pin(actual);}
const result={schema:"p196-prefix-room-portable-adapter-node-reproduction-v1",status:"PASS",node_version:process.version,builder:pin(builder),inputs:pin(inputRaw),report:pin(report),checks:built.report.passed,output_files:outputs,whole_outputs_exact:true,source_edits:0,audit_edits:0,native:0,provider_originals:0,ref_actions:0};
fs.writeFileSync(path.join(dir,"NODE_REPRODUCTION.json"),JSON.stringify(result,null,2)+"\n");
process.stdout.write(JSON.stringify(result)+"\n");
