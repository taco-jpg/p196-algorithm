"use strict";
const fs=require("node:fs"),path=require("node:path");
const [packet,out]=process.argv.slice(2);if(!packet||!out)throw Error("Usage: node REPRODUCE_CONTROL.cjs REVIEW_PACKET OUTPUT.json");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8"),j=p=>JSON.parse(read(p)),bind=j("INDEPENDENT_INPUT_BINDINGS.json");
const H=new Function(read(bind.hash_helpers)+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};")();
const check=new Function(read(bind.checker)+";return reviewTwentiethOwnerRetry;")();
const input={files:Object.fromEntries(bind.paths.map(p=>[p,read("inputs/"+p)])),rows:j(bind.current_rows),baseline_rows:j(bind.baseline_rows.file),metadata:j(bind.actual_metadata),author_report:j(bind.author_result)};
const report=check(input,H),text=JSON.stringify(report,null,2)+"\n";fs.writeFileSync(out,text);process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed_count,exact_expected:text===read("INDEPENDENT_CONTROL_CHECKS.json")})+"\n");if(report.failed_count)process.exitCode=1;
