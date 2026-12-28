import {readFileSync} from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),A=JSON.parse(readFileSync(new URL("ARTIFACT_PINS.json",import.meta.url),"utf8"));
const names=[...Object.keys(A.files),"ARTIFACT_PINS.json"],F=Object.fromEntries(names.map(n=>[n,readFileSync(new URL(n,import.meta.url),"utf8")]));
console.log(JSON.stringify(require("./run_returned_runner.cjs")(F),null,2));
