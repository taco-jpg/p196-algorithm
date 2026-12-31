import { readFile, writeFile } from "node:fs/promises";
import { run } from "./review.mjs";
const I=JSON.parse(await readFile(new URL("./complete-review-inputs.json",import.meta.url),"utf8"));
const result=run(I);
await writeFile(new URL("./reproduced-checks.json",import.meta.url),JSON.stringify(result,null,2)+"\n");
process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed,native_actions:0})+"\n");
if(result.failed)process.exitCode=1;
