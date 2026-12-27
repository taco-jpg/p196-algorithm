import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url)),root=path.dirname(here);
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const D=Function(read("author/streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",read("author/hash_text.js")+"\nreturn hashText;")(D);
const R=Function(read("author/review_helpers.js")+"\nreturn reviewHelpers;")()(H);
const manifest=JSON.parse(read("author/INPUT_MANIFEST.json")),files={};
for(const x of manifest.files){const text=read(x.path);if(!R.same(H(text),x.pin))throw Error("Input mismatch "+x.path);files[x.path]=text;}
const result=Function(read("author/check_intake.js")+"\nreturn checkFiveComposition;")()({files,manifest},H,R);
if(result.checks_failed)throw Error(JSON.stringify(result.checks.filter(x=>!x.pass)));
if(!R.same(result,JSON.parse(read("author/AUTHOR_CHECKS.json"))))throw Error("Saved report differs");
process.stdout.write(JSON.stringify(result,null,2)+"\n");
