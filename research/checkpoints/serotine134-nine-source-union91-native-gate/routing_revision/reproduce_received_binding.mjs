import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const here = new URL("./", import.meta.url);
const read = n => readFileSync(new URL(n, here), "utf8");
const X = JSON.parse(read("BINDING_INPUTS.json"));
const D = Function(read("streaming_digests.js") + "\nreturn makeStreamingDigests;")()();
const H = Function("D", read("hash_text.js") + "\nreturn hashText;")(D);
const C = {};
for (const r of X.core_inputs) {
 const t = execFileSync("git", ["show", r.commit + ":" + r.path], {encoding:"utf8",maxBuffer:8*1024*1024});
 const p=H(t);
 if(p.bytes!==r.bytes||p.git_blob!==r.git_blob||p.sha256!==r.sha256)throw Error("Core input mismatch "+r.path);
 C[r.relative_path]=t;
}
const bind=Function(read("bind_core.js")+"\nreturn bindRoutingCore;")();
const verify=Function(read("verify_binding.js")+"\nreturn verifyRoutingBinding;")();
const O=bind(C,X,H),report=verify(C,X,O,H);
for(const [n,t] of Object.entries(O)){
 const binding=process.argv[2];
 const actual=binding?execFileSync("git",["show",binding+":"+X.preparation.prefix+"/"+n],{encoding:"utf8",maxBuffer:8*1024*1024}):read(n==="PUBLICATION_READBACK.json"?"prepared_binding_PUBLICATION_READBACK.json":"../"+n);
 if(actual!==t)throw Error("Binding output mismatch "+n);
}
console.log(JSON.stringify(report,null,2));
