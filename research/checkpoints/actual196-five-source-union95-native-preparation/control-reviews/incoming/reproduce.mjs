import {readFileSync} from "node:fs";
const base=new URL("./",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+";return hashText;")(D);
const input=Function(read("read_input.js")+";return readReviewInput;")()(read,H);
const groups={};
for(const [name,file,fn]of [
 ["runtime_structure","review_runtime_structure.js","reviewRuntimeStructure"],
 ["source_and_closure","review_source_and_closure.js","reviewSourceAndClosure"],
 ["cache_metadata","review_cache_metadata.js","reviewCacheMetadata"],
 ["publication_binding","review_publication_binding.js","reviewPublicationBinding"]])
 groups[name]=Function(read(file)+";return "+fn+";")()(input.runtime,H);
groups.received174_authority=Function(read("check_received_data.js")+";return reviewFive95ReadyData;")()(input.received,H).checks;
const all=Object.entries(groups).flatMap(([group,rows])=>rows.map(x=>({group,...x})));
const result={schema:"p196-five95-independent-current-checks-v1",checks_passed:all.filter(x=>x.passed).length,checks_failed:all.filter(x=>!x.passed).length,groups:Object.fromEntries(Object.entries(groups).map(([k,v])=>[k,{passed:v.filter(x=>x.passed).length,failed:v.filter(x=>!x.passed).length}])),checks:all,failures:all.filter(x=>!x.passed)};
if(result.checks_failed||JSON.stringify(result,null,2)+"\n"!==read("INDEPENDENT_CHECKS.json"))throw Error("Independent current checks");
const report=JSON.parse(read("CONTROL_REVIEW.json")),contract=Function(read("check_control_report.js")+";return checkControlReport;")()(input.runtime,report,H);
if(contract.checks_failed||JSON.stringify(contract,null,2)+"\n"!==read("REPORT_CONTRACT_CHECKS.json"))throw Error("Current report contract");
console.log(JSON.stringify({status:"PASS",independent_current_checks:result.checks_passed,report_contract_checks:contract.checks_passed,failures:0,source_core:input.runtime.source_core,author_final:input.runtime.bound_metadata.sha,opaque_bodies_read:0,original_requests:0,native_processes:0}));
