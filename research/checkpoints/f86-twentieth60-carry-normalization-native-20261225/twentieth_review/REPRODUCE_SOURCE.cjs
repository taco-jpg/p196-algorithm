const fs=require("node:fs"),path=require("node:path");
const [packet,review,out]=process.argv.slice(2);if(!packet||!review||!out)throw Error("Usage: node REPRODUCE_SOURCE.cjs SOURCE_PACKET REVIEW_PACKET OUTPUT_JSON");
const read=(r,p)=>fs.readFileSync(path.join(r,p),"utf8"),B=JSON.parse(read(review,"INDEPENDENT_BINDINGS.json")),F={};
for(const row of B.current_packet_rows)F[row.path]=read(packet,row.path);
const M=JSON.parse(read(review,"ACTUAL_REVIEW_INPUTS.json"));M.accepted60_manifest=read(review,B.external_accepted60.file);
const H=eval(F["AUTHOR_HASH_HELPERS.js"]+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})");
const verify=eval(read(review,"INDEPENDENT_SOURCE_CHECKER.js")+"\nverifyCurrentTwentiethLowCarryReview");
const result=verify(F,M,H);fs.writeFileSync(out,JSON.stringify(result,null,2)+"\n");if(result.failed_count)process.exitCode=1;
