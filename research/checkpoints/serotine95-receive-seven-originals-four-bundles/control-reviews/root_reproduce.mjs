import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const root=path.dirname(path.dirname(fileURLToPath(import.meta.url)));
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("author/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("author/hash_text.js")+"\nreturn hashText;")(D);
const manifest=JSON.parse(read("author/INPUT_MANIFEST.json")),files={};
for(const row of manifest.files){const value=read(row.read_path);const pin=H(value);for(const k of ["bytes","sha256","git_blob"])if(pin[k]!==row.pin[k])throw Error("Input pin: "+row.path);files[row.path]=value;}
files["CURRENT_REVIEW_CONTRACT.json"]=read("REVIEW_CONTRACT.json");
const result=Function(read("control-reviews/root_check.js")+"\nreturn checkRootReceiver;")()(files,H);
if(result.checks_failed)throw Error(JSON.stringify(result.checks.filter(x=>!x.pass)));
const expected=JSON.parse(read("control-reviews/root_control.json")).independent_checks;
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Root reproduction differs");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
