import {readFileSync} from "node:fs";
const here=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const result=Function(here("check_binding.js")+"\nreturn checkBinding;")()(JSON.parse(here("BINDING_INPUTS.json")));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(here("BINDING_CHECKS.json"))))throw Error("Binding result differs");
console.log(JSON.stringify(result));
