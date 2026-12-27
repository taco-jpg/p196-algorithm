// Offline ordinary-text review only. No proof, intake, subprocess, network or original acquisition.
const fs = require("fs"), path = require("path"), crypto = require("crypto");
const root = path.resolve(process.argv[2] || __dirname);
const read = n => fs.readFileSync(path.join(root,n),"utf8");
const json = n => JSON.parse(read(n));
const digest = (s,kind="sha256") => crypto.createHash(kind).update(s,"utf8").digest("hex");
const canonical = x => x && typeof x==="object" ? Array.isArray(x) ? x.map(canonical) : Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])) : x;
const equal = (x,y) => JSON.stringify(canonical(x))===JSON.stringify(canonical(y));
let count=0;
function check(ok,name){if(!ok)throw Error(name);count++;}
function pin(text,p){check(Buffer.byteLength(text)===p.bytes,"bytes");check(digest(text)===p.sha256,"sha256");check(crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+Buffer.byteLength(text)+"\0"),Buffer.from(text)])).digest("hex")===p.git_blob,"git blob");}
const inv=json("EXACT_INVERSES.json");
for(const [kind,current,baseline] of [["wrapper","hosted_prefix_intake.py","baseline/executed_wrapper.py"],["workflow","workflow.yml","baseline/executed_workflow.yml"]]){
 let text=read(current);
 for(const g of [...inv.text[kind]].reverse()){
  pin(text,g.after);
  for(const s of [...g.occurrences].reverse()){
   check(text.slice(s.target_start_utf16,s.target_end_utf16)===g.to,"bounded replacement");
   text=text.slice(0,s.target_start_utf16)+g.from+text.slice(s.target_end_utf16);
  }
  pin(text,g.before);
 }
 check(text===read(baseline),"complete executed text inverse");
}
for(const [key,current,baseline] of [["outer_plan","plan.json","baseline/executed_outer_plan.json"],["current_result_plan","actual_result/source_pins.json","baseline/executed_result_plan.json"]]){
 const i=inv[key],x=json(current);pin(read(current),i.current);
 for(const g of i.groups){check(equal(x[g.path[0]],g.after),"JSON after");x[g.path[0]]=g.before;}
 check(JSON.stringify(x,null,2)+"\n"===read(baseline),"complete JSON inverse");
}
const api=json("SOURCE_API.json"),plan=json("plan.json"),rp=json("actual_result/source_pins.json");
for(const [field,file]of [["source","hosted_prefix_intake.py"],["workflow","workflow.yml"],["current_validator","intake_after_scalar_moving622_reuse.py"],["current_output_transport","intake_delta_content_transport_after622_v1.py"]])pin(read(file),api[field]);
const files={wrapper:"hosted_prefix_intake.py",intake:"intake_after_scalar_moving622_reuse.py",transport:"intake_delta_content_transport_after622_v1.py"};
for(const [kind,decls]of Object.entries(api.functions))for(const d of decls){const slice=read(files[kind]).slice(d.start_utf16,d.end_utf16);check(slice===d.text,"complete function");pin(slice,d);}
const original=json("actual/ORIGINAL622_MODULES.json"),required=json("actual/COMPLETE_ORIGINAL100.json"),proof=json("actual/ORIGINAL_NATIVE_PLAN.json"),transport=json("actual/TRANSPORT_ARTIFACT.json");
check(Object.keys(original).length===622,"622 original");
check(Object.keys(required.records).length===100,"100 closure");
for(const [name,r]of Object.entries(required.records))check(equal(r,original[name]),"complete record "+name);
check(equal(rp.transport_artifact,transport),"original transport exact");
check(equal(proof.target_order,transport.accepted_target_order),"exact target order");
check(new Set([...Object.keys(original),...proof.target_order]).size===625,"distinct625 membership");
check(plan.expected_result.accepted_target_count===3 && plan.expected_result.pairs===625,"3 to625");
check(proof.target_order.length===3 && proof.target_counts.printed_endpoints===9,"nine endpoints");
check(digest(read("hosted_prefix_intake.py"))===plan.runner.sha256,"wrapper plan binding");
check(digest(read("actual_result/source_pins.json"))===plan.result_intake.plan.sha256,"current intake plan binding");
check(read("workflow.yml").includes(digest(read("plan.json"))),"workflow plan binding");
const sparse=json("SPARSE_BINDINGS.json");check(sparse.bindings.length===80,"80 sparse paths");check(new Set(sparse.bindings.map(x=>x.path)).size===80,"unique sparse");
for(const x of sparse.bindings)check(x.mode==="100644"&&x.type==="blob"&&/^[0-9a-f]{40}$/.test(x.git_blob),"complete sparse binding");
const checks=json("STATIC_CHECKS.json");check(checks.count===checks.checks.length,"check inventory");check(checks.checks.every(x=>x.status==="PASS"),"static pass");
console.log(JSON.stringify({status:"PASS_OFFLINE_STATIC_ONLY",checks:count,runtime:0,proofs:0,originals:0,refs:0}));
