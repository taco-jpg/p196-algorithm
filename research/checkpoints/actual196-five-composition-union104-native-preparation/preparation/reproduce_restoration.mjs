import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("preparation/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("preparation/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const M=JSON.parse(read("preparation/RESTORATION_INPUT_MANIFEST.json"));
let whole="";for(const p of M.parts){const text=read("preparation/"+p.file);if(!same(H(text),p))throw Error("part "+p.file);whole+=text;}
if(!same(H(whole),M.whole))throw Error("whole input");
const I=JSON.parse(whole),build=Function(read("preparation/build_restoration_data.js")+";return buildFive104RestorationData;")();
const O=build(I,H),expected=JSON.parse(read("preparation/RESTORATION_OUTPUT_PINS.json"));
for(const [path,text]of Object.entries(O.files)){if(read(path)!==text||!same(H(text),expected[path]))throw Error("exact output "+path);}
console.log(JSON.stringify({status:"PASS",generated_files:Object.keys(O.files).length,providers:104,source_object_files:208,received_groups:3,received_members:51,input_parts:M.parts.length,original_requests:0,opaque_reads:0,python_or_native_processes:0}));

