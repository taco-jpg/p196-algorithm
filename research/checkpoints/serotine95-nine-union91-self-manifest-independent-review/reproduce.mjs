import { readFileSync } from "node:fs";
const readText=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const D=Function(readText("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H=Function("D",readText("hash_text.js")+"\nreturn hashText;")(D);
const result=Function("readText","H",readText("reproduce.js")+"\nreturn reproduceReview(readText,H);")(readText,H);
console.log(JSON.stringify(result,null,2));
