import { readFileSync } from "node:fs";
const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const makeHash = Function(read("hash_factory.js")+";return makeHash;")();
const H = makeHash(read("streaming_digests.js"),read("hash_text.js"));
const samePin = (actual,expected) => actual.bytes===expected.bytes && actual.sha256===expected.sha256 && actual.git_blob===(expected.git_blob||expected.git_blob_sha1);
const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));
const joined=manifest.parts.map(p=>{const body=read(p.path);if(!samePin(H(body),p))throw Error("Input part "+p.path);return body;}).join("");
if(!samePin(H(joined),manifest.complete))throw Error("Complete input mismatch");
const input=JSON.parse(joined);
const check=Function(read("check_source_delta.js")+";return checkBinderRepair;")();
const build=Function(read("build_reports.js")+";return buildBinderReview;")();
const contract=Function(read("check_report_contract.js")+";return checkBinderReport;")();
const transform=Function(input.author_documents.pure_transform.body+";return repairUnusedPrivateBinder;")();
const results=[];
for(const m of input.modules){
 const name=m.config.name,dir="reports/"+name;
 const result=check(m,H),report=build(m,result,H),rc=contract(m,result,report,H);
 if(result.failed||rc.failed)throw Error("Review failed "+name);
 report.report_contract_checks={passed:rc.passed,failed:rc.failed,separate_from_current_source_checks:true};
 const exact=(path,value)=>{if(read(path)!==JSON.stringify(value,null,2)+"\n")throw Error("Returned document differs "+path);};
 exact(dir+"/SOURCE_DELTA_CHECKS.json",result);
 exact(dir+"/REPORT_CONTRACT_CHECKS.json",rc);
 exact(dir+"/COMBINED_REVIEW.json",report);
 if(transform(m.old_source.content)!==m.current_source.content)throw Error("Author pure transform mismatch "+name);
 results.push({module:m.config.module,source:result.passed,contract:rc.passed,failed:0});
}
const pins=JSON.parse(read("CURRENT_FILE_PINS.json"));
for(const [path,pin] of Object.entries(pins.files)){if(!samePin(H(read(path)),pin))throw Error("Published file pin "+path);}
console.log(JSON.stringify({status:"PASS",modules:results,source_checks:results.reduce((s,x)=>s+x.source,0),contract_checks:results.reduce((s,x)=>s+x.contract,0),failed:0,exact_author_string_transforms:4,lean_executed:false,scalar_executed:false,original_terminal_read:false},null,2));
