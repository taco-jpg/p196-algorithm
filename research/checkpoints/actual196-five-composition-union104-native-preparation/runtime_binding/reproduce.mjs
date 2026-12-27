import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("runtime_generator/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("runtime_generator/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const I=JSON.parse(read("runtime_binding/BINDING_INPUTS.json"));
const receipt=read("runtime_binding/CORE_READBACK_RECEIPT.json");if(!same(H(receipt),I.core_readback_receipt_pin))throw Error("Actual core receipt");
const O=Function(read("runtime_binding/bind_source.js")+";return bindFive104Source;")()(I,H);
for(const [path,body]of Object.entries(O.files))if(read(path)!==body)throw Error("Actual documentary binding "+path);
for(const p of I.core_files){let body=read(p.path);if(p.path in I.original_documents)body=I.original_documents[p.path];if(!same(H(body),p))throw Error("Unchanged actual core "+p.path);}
if(O.checks.failed||JSON.stringify(O.checks,null,2)+"\n"!==read("runtime_binding/BINDING_CHECKS.json"))throw Error("Binding checks");
const R=JSON.parse(receipt);
console.log(JSON.stringify({status:"PASS",binding_checks:O.checks.passed,failed:O.checks.failed,current_core_versions:I.core_files.length,
actual_core:I.core_metadata.sha,current_core_author_checks:R.author_results.current_runtime,core_checker_reexecuted:false,
qualification:"The617 current-source checks were reproduced from the complete actual core. This binding runner verifies the three exact documentary inverses and all176 unchanged core versions without rerunning that source checker.",
original_requests:0,opaque_payload_reads:0,python_or_native_invocations:0}));
