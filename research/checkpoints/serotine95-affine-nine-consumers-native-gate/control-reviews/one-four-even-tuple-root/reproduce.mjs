import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const m=JSON.parse(read("INPUTS_MANIFEST.json")),raw=read("INPUTS.json");
if(!["bytes","sha256","git_blob"].every(k=>H(raw)[k]===m.input[k]))throw Error("input pin");
const L=new Function(read("declarations.js")+";return {declarations,auditExamples,explicitArguments};")(),PY=new Function(read("python_regions.js")+";return pythonRegions;")();
const R=new Function(read("review_tuple_control.js")+";return reviewTupleControl;")()(JSON.parse(raw),H,L,PY);
if(JSON.stringify(R)!==JSON.stringify(JSON.parse(read("CONTROL_REVIEW.json"))))throw Error("review mismatch");
console.log(JSON.stringify({status:R.status,checks_passed:R.checks_passed,checks_failed:R.checks_failed,native_runs:0,original_requests:0,prior_parser_replays:0}));
