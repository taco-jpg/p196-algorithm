import {readFileSync} from "node:fs";
const read = name => readFileSync(new URL(name,import.meta.url),"utf8");
const input = JSON.parse(read("BUILD_INPUTS.json"));
const build = new Function(read("build_high17_zero.js")+"\nreturn buildHighSeventeenZeroGuard;")();
const got = build(input);
for (const [key,file] of Object.entries({source:"HighSeventeenZeroForwardGuard.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json",ledger:"FRAME_LEDGER.json"})) {
 if(got[key]!==read(file)) throw new Error("Whole build mismatch: "+file);
}
const review = new Function(read("review_high17_zero.js")+"\nreturn reviewHigh17ZeroForward;")();
const report = JSON.stringify(review(JSON.parse(read("REVIEW_INPUTS.json"))),null,2)+"\n";
if(report!==read("AUTHOR_REVIEW.json")) throw new Error("Whole review mismatch");
process.stdout.write("Exact source construction and author arithmetic checks reproduced. SOURCE_ONLY_UNCOMPILED; no Lean execution.\n");
