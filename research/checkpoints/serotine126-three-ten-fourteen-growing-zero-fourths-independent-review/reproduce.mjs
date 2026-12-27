import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
let whole="";
for(const part of manifest.parts){
 const body=read(part.path);
 if(JSON.stringify(H(body))!==JSON.stringify(part.pin))throw Error("Input part pin: "+part.path);
 whole+=body;
}
if(JSON.stringify(H(whole))!==JSON.stringify(manifest.whole_pin))throw Error("Whole input pin");
const input=JSON.parse(whole);
const result=Function(read("check_review.js")+"\nreturn reviewForwardFourths;")()(input,H);
if(result.checks_failed)throw Error(JSON.stringify(result.checks.filter(x=>!x.pass)));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("CHECKS.json"))))throw Error("Independent result mismatch");
const report=JSON.parse(read("COMBINED_REVIEW.json"));
const contract=Function(read("check_contract.js")+"\nreturn checkForwardReviewContract;")()(report,input,result,H);
if(contract.checks_failed)throw Error(JSON.stringify(contract.checks.filter(x=>!x.pass)));
if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(read("CONTRACT_CHECKS.json"))))throw Error("Contract result mismatch");
const author=Function(read("run_author_returned.js")+"\nreturn runAuthorReturned;")()(input);
if(author.result.checks_failed)throw Error("Author reproduction failed");
process.stdout.write(JSON.stringify({
 independent_checks:result.checks_passed,independent_failures:result.checks_failed,
 contract_checks:contract.checks_passed,contract_failures:contract.checks_failed,
 author_checks:author.result.checks_passed,author_failures:author.result.checks_failed,
 report_pin:H(read("COMBINED_REVIEW.json")),input_pin:H(whole),
 mode:"STATIC_SOURCE_API_REPRODUCTION_NO_LEAN_OR_ORIGINAL_REQUESTS"
},null,2)+"\n");
