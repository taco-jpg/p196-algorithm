import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const D=Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));let text="";
for(const p of manifest.parts){const body=read(p.path);if(!same(H(body),p.pin))throw Error("Part mismatch "+p.path);text+=body;}
if(!same(H(text),manifest.complete_input))throw Error("Complete input mismatch");
const E=JSON.parse(text),L=Function(read("lean_text_helpers.js")+"\nreturn makeSourceReviewHelpers;")()();
const named=Function(read("named_header.js")+"\nreturn named;")();
const check=Function(read("check_source.js")+"\nreturn checkEightThirteenFive;")();
const make=Function(read("make_report.js")+"\nreturn makeEightThirteenFiveReport;")();
const contract=Function(read("check_report_contract.js")+"\nreturn checkEightThirteenFiveContract;")();
const reproduceAuthor=Function(read("reproduce_current_author.js")+"\nreturn reproduceAuthor8135;")();
const author=reproduceAuthor(E);if(!same(author,E.author.reproduction))throw Error("Author runner mismatch");
const C=check(E,H,L,named),R=make(E,H,L,C),K=contract(R,E,H,L,C);R.report_contract_checks={checks_passed:K.checks_passed,checks_failed:K.checks_failed};
for(const [p,v] of [["SOURCE_CHECKS.json",C],["REPORT_CONTRACT_CHECKS.json",K],["COMBINED_REVIEW.json",R]])if(!same(v,JSON.parse(read(p))))throw Error("Review reproduction mismatch "+p);
if(C.checks_failed||K.checks_failed)throw Error("Review blocker");
process.stdout.write(JSON.stringify({status:R.status,source_checks:C.checks_passed,contract_checks:K.checks_passed,current_author_checks:JSON.parse(author.stdout).checks,checks_failed:0,scalar_enumeration_reexecutions:0,native_acceptance:false})+"\n");
