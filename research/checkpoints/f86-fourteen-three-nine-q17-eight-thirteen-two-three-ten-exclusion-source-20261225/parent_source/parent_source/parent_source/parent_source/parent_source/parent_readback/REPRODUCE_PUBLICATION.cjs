"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const dir=path.resolve(process.argv[2]),out=process.argv[3];
if(!out)throw new Error("Usage: node REPRODUCE_PUBLICATION.cjs SIDECAR REPORT.json");
const read=p=>fs.readFileSync(path.join(dir,p),"utf8");
const H=vm.runInNewContext(read("PUBLICATION_HASH_HELPERS.js")+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})",{});
const verify=vm.runInNewContext(read("PUBLICATION_DATA_CHECKER.js")+"\nverifyQ17Eight20Publication",{});
const report=verify(JSON.parse(read("ACTUAL_GIT_EVIDENCE.json")),H);
fs.writeFileSync(out,H.canon(report)+"\n");if(report.failed.length)process.exitCode=1;
