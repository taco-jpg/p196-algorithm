import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(here,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const rawH=Function("D",read("hash_text.js")+"\nreturn hashText;")(D),hashes=new Map();
const H=s=>{if(!hashes.has(s))hashes.set(s,rawH(s));return hashes.get(s);};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(ok,m)=>{if(!ok)throw Error(m);};
const check=(s,p)=>{const h=H(s);need(h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob,"Complete text pin mismatch "+(p.path||"serialized"));return s;};
const M=JSON.parse(read("INPUT_MANIFEST.json"));
const serialized=M.parts.map(p=>check(read(p.path),p)).join("");check(serialized,M.serialized);
const dag=JSON.parse(serialized);need(dag.schema==="p196-lossless-review-input-dag-v1"&&dag.nodes.length===M.node_count,"Input DAG schema/count");
function expand(v,active=new Set()){if(Array.isArray(v))return v.map(x=>expand(x,active));if(v&&typeof v==="object"){if(Object.keys(v).length===1&&Object.hasOwn(v,"__review_node__")){const n=v.__review_node__;need(Number.isInteger(n)&&n>=0&&n<dag.nodes.length&&!active.has(n),"Invalid/cyclic input node");const next=new Set(active);next.add(n);return expand(dag.nodes[n],next);}return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,expand(x,active)]));}return v;}
const expanded=expand(dag.root);check(JSON.stringify(expanded),M.expanded_serialized);
const references=new Map(M.text_references.map(p=>[p.path,p])),memo=new Map();
function hydrate(v){if(Array.isArray(v))return v.map(hydrate);if(v&&typeof v==="object"){if(Object.keys(v).length===1&&v.__review_text_reference__){const r=v.__review_text_reference__;need(same(references.get(r.path),r)&&!r.path.startsWith("/")&&!r.path.split("/").some(x=>!x||x===".."||x==="."),"Unbound ordinary text reference");if(!memo.has(r.path))memo.set(r.path,check(read(r.path),r));return memo.get(r.path);}return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,hydrate(x)]));}return v;}
const I=hydrate(expanded);need(memo.size===references.size,"Unused or missing ordinary input text");
const run=(file,name,input,resultPath)=>{const fn=Function(read(file)+"\nreturn "+name+";")(),result=fn(input,H);need(same(result,JSON.parse(read(resultPath)))&&result.checks_failed===0,"Current independent result differs "+resultPath);return result;};
const installer=run("check_installers.js","inspectHistoryInstallers",I.installer,"checks/INSTALLER_RESULT.json");
const data=run("check_data.js","checkNextEightDataIndependent",I.data,"checks/DATA_RESULT.json");
const runtime=run("check_runtime.js","checkNextEightRuntimeIndependent",I.runtime,"checks/RUNTIME_RESULT.json");
const binding=run("check_binding.js","checkNextEightBindingIndependent",I.binding,"checks/BINDING_RESULT.json");
const side=run("side-v1/check_custody.js","checkV1CustodyAssist",I.v1_custody_only,"side-v1/REPRODUCTION_RESULT.json");
const reportInput=JSON.parse(read("REPORT_BUILD_INPUTS.json")),report=Function(read("build_report.js")+"\nreturn buildNextEightIndependentReport;")()(reportInput);
need(same(report,JSON.parse(read("CONTROL_REVIEW.json"))),"Complete review report differs");
const contract=Function(read("check_report_contract.js")+"\nreturn verifyNextEightReviewContract;")()(report,reportInput.contract);
need(same(contract,JSON.parse(read("checks/CONTRACT_RESULT.json")))&&contract.checks_failed===0,"Current48-role contract result differs");
console.log(JSON.stringify({current_independent_passed:installer.checks_passed+data.checks_passed+runtime.checks_passed+binding.checks_passed,current_independent_failed:0,installer:installer.checks_passed,data:data.checks_passed,runtime:runtime.checks_passed,binding:binding.checks_passed,contract:contract.checks_passed,side_v1_custody_only:side.checks_passed,complete_ordinary_texts:memo.size,input_parts:M.parts.length,original_requests:0,native_processes:0,ref_mutations:0}));
