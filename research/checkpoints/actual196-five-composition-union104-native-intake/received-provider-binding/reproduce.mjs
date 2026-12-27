import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
const root = new URL(".", import.meta.url);
const read = p => readFileSync(fileURLToPath(new URL(p, root)), "utf8");
const D = Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const H = Function("D", read("hash_text.js")+"\nreturn hashText;")(D);
const run = Function(read("reproduce.js")+"\nreturn reproduceBinding;")();
process.stdout.write(JSON.stringify(run(read,H),null,2)+"\n");
