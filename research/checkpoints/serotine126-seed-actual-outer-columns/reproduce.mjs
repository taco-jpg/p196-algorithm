import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const run = Function("return (" + readFileSync(join(here, "reproduce.js"), "utf8") + ")")();
const result = run(name => readFileSync(join(here, name), "utf8"));
console.log(JSON.stringify(result, null, 2));
if (result.failed !== 0) process.exitCode = 1;
