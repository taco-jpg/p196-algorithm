import fs from "node:fs";
const here=new URL("./",import.meta.url);
const gate=new URL("../",here);
const read=n=>fs.readFileSync(new URL(n,here),"utf8");
const readGate=n=>fs.readFileSync(new URL(n,gate),"utf8");
const need=(ok,msg)=>{if(!ok)throw Error(msg);};
const H=new Function("D",read("hash_text.js")+"\nreturn hashText;")(
 new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()());
const R=new Function(read("review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const programs=JSON.parse(read("PROGRAM_BINDINGS.json"));
for(const p of programs.files)need(R.same(H(read(p.path)),p.pin),"program pin: "+p.path);
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
let full="";
for(const p of manifest.parts){
 const s=read(p.path);need(R.same(H(s),p.pin),"input part pin: "+p.path);full+=s;
}
need(R.same(H(full),manifest.complete_input),"complete input pin");
const input=JSON.parse(full);
const built=new Function(read("build_transport.js")+"\nreturn buildTransport;")()(input,H,R);
const checks=new Function(read("check_transport.js")+"\nreturn checkTransport;")()(input,built,H,R);
need(checks.checks_failed===0,"author blockers");
const outputs=new Function(read("finish_transport.js")+"\nreturn finishTransport;")()(input,built,checks,H,R);
const expected=JSON.parse(read("GENERATED_FILE_PINS.json"));
need(R.same(Object.keys(outputs).sort(),expected.files.map(p=>p.path).sort()),"generated path set");
for(const p of expected.files){
 need(R.same(H(outputs[p.path]),p.pin),"generated pin: "+p.path);
 need(outputs[p.path]===readGate(p.path),"published whole text: "+p.path);
}
process.stdout.write(JSON.stringify({status:"EXACT_RETURNED_TEXT_REPRODUCTION",
 checks_passed:checks.checks_passed,checks_failed:checks.checks_failed,generated_files:expected.files.length,
 actual_data_snapshot:input.snapshot.commit.sha,planned_runtime_parent:input.publication_parent.sha,
 runtime_source_commit:null,native_processes:0,original_endpoint_requests:0,binary_payload_reads:0,log_payload_reads:0,ref_actions:0},null,2)+"\n");
