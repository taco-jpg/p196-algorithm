import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";
const root = dirname(fileURLToPath(import.meta.url));
const readText = name => readFileSync(join(root, name), "utf8");
const run = new Function(readText("reproduce_packet.js") + "\nreturn reproducePacket;")();
process.stdout.write(JSON.stringify(run(readText), null, 2) + "\n");
