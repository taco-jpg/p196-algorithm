import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";
const root = dirname(fileURLToPath(import.meta.url));
const read = name => readFileSync(join(root, name), "utf8");
const run = new Function("return " + read("reproduce_author.js"))();
console.log(JSON.stringify(run(read), null, 2));
