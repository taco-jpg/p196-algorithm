import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const S=JSON.parse(read("INPUT_REFERENCES.json"));
const I=new Function(read("resolve_inputs.js")+";return resolveNineInputs;")()(S,read,H);
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")(),PY=new Function(read("python_regions.js")+";return pythonRegions;")();
const R=new Function(read("review_nine_control.js")+";return reviewNineControl;")()(I,H,L,PY);
if(JSON.stringify(R)!==JSON.stringify(JSON.parse(read("CONTROL_REVIEW.json"))))throw Error("Review mismatch");
console.log(JSON.stringify({status:R.status,checks_passed:R.checks_passed,checks_failed:R.checks_failed,native_runs:0,original_requests:0,prior_parser_replays:0,source_modules:9,accepted_providers:91}));
