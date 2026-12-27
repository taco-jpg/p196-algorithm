import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const root = dirname(fileURLToPath(import.meta.url));
const read = name => readFileSync(join(root, name), "utf8");
const run = new Function(read("reproduce_author_packet.js") + "\nreturn reproduceAuthorPacket;")();
const result = run(read);
console.log(JSON.stringify(result, null, 2));
