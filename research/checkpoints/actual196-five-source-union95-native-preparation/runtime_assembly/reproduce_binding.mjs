import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("runtime_assembly/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("runtime_assembly/hash_text.js")+";return hashText;")(D);
const B=JSON.parse(read("runtime_assembly/BINDING_INPUTS.json"));
for(const f of B.frames)if(read(f.path)!==f.after)throw Error("current bound document "+f.path);
const check=Function(read("runtime_assembly/check_binding.js")+";return checkFive95Binding;")();
const R=check(B,H);if(R.checks_failed||JSON.stringify(R,null,2)+"\n"!==read("runtime_assembly/BINDING_CHECKS.json"))throw Error("binding checks");
const virtual={};
for(const [p,pin]of Object.entries(B.core_manifest.files)){const frame=B.frames.find(f=>f.path===p),body=frame?frame.before:read(p);if(["bytes","sha256","git_blob"].some(k=>H(body)[k]!==pin[k]))throw Error("complete core file "+p);virtual[p]=body;}
const m=read("CURRENT_CORE_FILE_MANIFEST.json");if(["bytes","sha256","git_blob"].some(k=>H(m)[k]!==B.current_core_manifest_pin[k]))throw Error("core manifest");
virtual["CURRENT_CORE_FILE_MANIFEST.json"]=m;
const run=Function(read("runtime_assembly/run_returned_runner.js")+";return runReturnedRunner;")();
const prior=run(virtual);
console.log(JSON.stringify({status:"PASS",binding_checks:R.checks_passed,failures:0,unchanged_core_reproduction:prior.outputs,core_text_count:Object.keys(virtual).length}));
