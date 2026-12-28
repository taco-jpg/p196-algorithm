import { readFileSync } from "node:fs";
const read=name=>readFileSync(name,"utf8");
const H=Function(read("hash_runtime.cjs")+"\nreturn hashText;")();
const I=JSON.parse(read("INPUTS.json")),R=JSON.parse(read("AUTHOR_REPORT.json"));
for(const [name,pin]of Object.entries(R.reproduction.files))if(JSON.stringify(H(read(name)))!==JSON.stringify(pin))throw Error("Complete publication pin mismatch "+name);
const C=Function(read("check_source.cjs")+"\nreturn checkAuthor;")()(I,H);
if(C.checks_failed||JSON.stringify(C)!==JSON.stringify(JSON.parse(read("CHECKS.json"))))throw Error("Complete recovered checks differ");
if(R.role!=="SOURCE_AUTHOR"||R.source_core!==I.identity.core||R.binding!==I.identity.bound||R.runtime_source!==I.identity.runtime||R.independent_approval!==false||R.actual_native_acceptance!==false)throw Error("Author attribution/current authority differs");
console.log(JSON.stringify({schema:"p196-reflected-carry-retry-parser-returned-author-v1",status:R.status,source_core:R.source_core,binding:R.binding,runtime_source:R.runtime_source,checks_passed:C.checks_passed,checks_failed:C.checks_failed,complete_checks_pin:H(JSON.stringify(C,null,2)+"\n"),reference_count:C.reference_count,reference_bytes:C.reference_bytes,source:R.source,static_packet:R.static_packet,operations:I.operations}));
