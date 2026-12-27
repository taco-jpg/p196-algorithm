import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const base=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(base,n),"utf8");
const input=read("INPUTS.json"),program=read("build_packet.js"),self=read("reproduce.mjs");
const build=eval("("+program+")"),U=eval(JSON.parse(input).utilities);
const a=build(input,program,self),b=build(input,program,self);
if(a.packet_raw!==b.packet_raw)throw Error("two source/data constructions differ");
if(a.packet_raw!==read("SOURCE_PACKET.json"))throw Error("whole frozen packet mismatch");
for(const [n,s] of Object.entries(a.files)){
 if(read(n)!==s)throw Error("member bytes differ: "+n);
}
const result={
 schema:"p196-actualG-seventh-room-reproduction-v1",
 status:"PASS_EXACT_WHOLE_PACKET",
 packet:U.pin(a.packet_raw),input:U.pin(input),program:U.pin(program),
 reproducer:U.pin(self),author_report:U.pin(a.files["AUTHOR_CHECKS.json"]),
 checks:a.report.check_count,findings:a.report.finding_count,files:Object.keys(a.files).length,
 node:process.version,native:0,provider_originals:0,refs:0
};
const text=JSON.stringify(result,null,2)+"\n";
fs.writeFileSync(path.join(base,"REPRODUCTION_RESULT.json"),text);
if(read("REPRODUCTION_RESULT.json")!==text)throw Error("reproduction receipt write mismatch");
process.stdout.write(JSON.stringify({result:U.pin(text),packet:result.packet,checks:result.checks,findings:result.findings})+"\n");
