import {readFileSync} from "node:fs";
const base=new URL("../",import.meta.url),read=p=>readFileSync(new URL(p,base),"utf8");
const D=Function(read("preparation/streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",read("preparation/hash_text.js")+";return hashText;")(D);
const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const manifest=JSON.parse(read("installer_draft/INPUT_MANIFEST.json"));
let text="";for(const part of manifest.parts){const body=read("installer_draft/"+part.file);if(!same(H(body),part))throw Error("Input part");text+=body;}
if(!same(H(text),manifest.whole))throw Error("Whole input");
const I=JSON.parse(text),a=Function(read("installer_draft/build_existing_git4.js")+";return buildExistingGit4;")()(I.existing,H),b=Function(read("installer_draft/build_received_git6.js")+";return buildReceivedGit6;")()(I.received,H);
if(read("restore_existing_git4.py")!==a.source||read("restore_received_git6.py")!==b.source)throw Error("Complete source reproduction");
const result=Function(read("installer_draft/check_installers.js")+";return checkInstallers;")()(I,{existing:a,received:b},H);
if(JSON.stringify(result,null,2)+"\n"!==read("installer_draft/AUTHOR_CHECKS.json")||result.failed)throw Error("Current static result");
console.log(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed,parts:manifest.parts.length,source_programs:2,python_or_native_invocations:0,original_requests:0}));
