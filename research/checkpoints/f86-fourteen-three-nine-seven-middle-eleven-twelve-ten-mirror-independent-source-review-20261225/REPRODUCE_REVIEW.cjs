"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const root=path.resolve(process.argv[2]||__dirname),out=process.argv[3];if(!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs PACKET OUTPUT");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),R=JSON.parse(read("INPUT_RECIPE.json")),realm=vm.createContext({});
vm.runInContext(read("REVIEWED_HASH_HELPERS.js")+"\nthis.H={fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};",realm);
vm.runInContext(read("INDEPENDENT_DATA_CHECKER.js")+"\nthis.verify=verifyMirror23Independent;",realm);
const files={};for(const r of R.inputs){const s=read(r.packet_file),f=realm.H.fingerprint(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(f[k]!==r[k])throw Error("Input mismatch "+r.path);files[r.path]=s;}
const result=realm.verify({files,evidence:JSON.parse(read(R.evidence_file)),author_reproduction:R.author_reproduction},realm.H),text=JSON.stringify(result,null,2)+"\n";fs.writeFileSync(out,text);if(text!==read(R.expected_report.file))throw Error("Report differs");if(result.failed)throw Error("Independent failure");process.stdout.write(JSON.stringify({checks:result.check_count,failed:result.failed,whole_report_equal:true})+"\n");
