import {readFileSync} from "node:fs";
import {dirname,join} from "node:path";
import {fileURLToPath} from "node:url";
const root=dirname(fileURLToPath(import.meta.url)),read=p=>readFileSync(join(root,p),"utf8");
const manifest=JSON.parse(read("INPUT_FILE_MANIFEST.json"));
const files=Object.fromEntries(manifest.rows.map(x=>[x.source_path,read(x.review_path)]));
const H=new Function(read("HASH_HELPERS.js")+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries};")();
for(const x of manifest.rows){const h=H.fingerprint(files[x.source_path]);if(["bytes","sha256","git_blob_sha1","mode"].some(k=>h[k]!==x[k]))throw Error("Input mismatch "+x.source_path);}
const result=new Function(read("INDEPENDENT_DATA_CHECKER.js")+";return reviewQ17Next;")()(files,JSON.parse(read("INDEPENDENT_DATA_EVIDENCE.json")),H);
if(H.canon(result)+"\n"!==read("INDEPENDENT_DATA_REPORT.json")||result.failed.length)throw Error("Review differs");
process.stdout.write(JSON.stringify({status:result.status,check_count:result.check_count})+"\n");
