import {readFileSync} from "node:fs";
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const H=new Function(read("hash_factory.js")+";return makeHash;")()(read("streaming_digests.js"),read("hash_text.js"));
const R=new Function(read("review_routing.js")+";return reviewOwnedRouting;")()(JSON.parse(read("INPUT.json")),H);
if(JSON.stringify(R)!==JSON.stringify(JSON.parse(read("CONTROL_REVIEW.json"))))throw Error("Current routing report mismatch");
process.stdout.write(JSON.stringify({status:R.status,current_checks:R.checks_passed,failed:R.checks_failed,native_acceptance:false})+"\n");
