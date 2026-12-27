import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const im=JSON.parse(read("INPUTS_MANIFEST.json")),raw=read(im.input.path);
if(!["bytes","sha256","git_blob"].every(k=>H(raw)[k]===im.input[k]))throw Error("input pin");
const P={};for(const [p,pin]of Object.entries(im.programs)){P[p]=read(p);if(JSON.stringify(H(P[p]))!==JSON.stringify(pin))throw Error("program "+p);}
const O=new Function(P["assemble_tuple_packet.js"]+";return assembleTuplePacket;")()(JSON.parse(raw),P,H);
const E=JSON.parse(read("GENERATED_FILE_PINS.json"));for(const [p,pin]of Object.entries(E.files))if(JSON.stringify(H(O.files[p]))!==JSON.stringify(pin))throw Error("output "+p);
const actual=JSON.parse(read("../../CURRENT_CORE_FILE_MANIFEST.json"));if(JSON.stringify(actual)!==JSON.stringify(O.manifest))throw Error("core manifest");
console.log(JSON.stringify({status:"PASS_STATIC_TUPLE_PREPARATION",checks_passed:O.result.checks_passed,checks_failed:0,assembled_files:Object.keys(O.files).length,native_executed:false,prior_transcript_parser_executed:false}));
