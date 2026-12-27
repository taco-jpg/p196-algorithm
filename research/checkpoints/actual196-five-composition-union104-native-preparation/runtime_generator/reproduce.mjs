import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("runtime_generator/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("runtime_generator/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const M=JSON.parse(read("runtime_generator/INPUT_MANIFEST.json"));let text="";
for(const part of M.parts){const body=read("runtime_generator/"+part.file);if(!same(H(body),part))throw Error("Input part "+part.file);text+=body;}
if(!same(H(text),M.whole))throw Error("Whole current input");
const I=JSON.parse(text),O=Function(read("runtime_generator/build_runtime.js")+"\n"+read("runtime_generator/package_runtime.js")+";return packageFive104Runtime;")()(I,H);
const checks=Function(read("runtime_generator/check_runtime.js")+";return checkFive104Runtime;")()(I,O,H);
if(checks.failed)throw Error("Current runtime checks");
O.files["AUTHOR_CHECKS.json"]=JSON.stringify(checks,null,2)+"\n";
const expected=JSON.parse(read("runtime_generator/OUTPUT_PINS.json"));
if(Object.keys(expected).length!==Object.keys(O.files).length)throw Error("Current output cardinality");
for(const [path,body]of Object.entries(O.files)){if(read(path)!==body||!same(H(body),expected[path]))throw Error("Complete output "+path);}
console.log(JSON.stringify({status:checks.status,passed:checks.passed,failed:checks.failed,generated_files:Object.keys(O.files).length,input_parts:M.parts.length,frames:O.frames.length,control_roles:Object.keys(O.roles).length,counts:O.scope,python_or_native_invocations:0,original_requests:0,opaque_payload_reads:0}));
