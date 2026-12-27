import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
const root=dirname(fileURLToPath(import.meta.url));
const read=p=>readFileSync(join(root,p),"utf8");
const manifest=JSON.parse(read("INPUT_FILE_MANIFEST.json"));
const files=Object.fromEntries(manifest.rows.map(r=>[r.source_path,read(r.review_path)]));
const H=new Function(read("HASH_HELPERS.js")+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};")();
for(const r of manifest.rows){const h=H.fingerprint(files[r.source_path]);if(h.bytes!==r.bytes||h.sha256!==r.sha256||h.git_blob_sha1!==r.git_blob_sha1)throw Error("Input mismatch: "+r.source_path);}
const checker=new Function(read("INDEPENDENT_DATA_CHECKER.js")+";return reviewQ17EightSource;")();
const result=checker({files,evidence:JSON.parse(read("INDEPENDENT_DATA_EVIDENCE.json"))},H);
if(H.canon(result)+"\n"!==read("INDEPENDENT_DATA_REPORT.json"))throw Error("Saved report mismatch");
if(result.failed.length)throw Error("Independent review failed");
process.stdout.write(JSON.stringify({status:result.status,check_count:result.check_count,failed:result.failed})+"\n");
