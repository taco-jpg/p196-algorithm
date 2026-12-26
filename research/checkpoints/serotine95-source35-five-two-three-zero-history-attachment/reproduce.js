// Node.js reproduction of static source checks only. No Lean or external process.
const fs=require("fs"),path=require("path");
const root=__dirname;
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const verify=new Function(read("verify_source_packet.js")+"\nreturn verifySourcePacket;")();
const result=verify(JSON.parse(read("VERIFIER_INPUTS.json")),U,G);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
process.exitCode=result.checks_failed?1:0;
