import fs from "node:fs";
import {reviewLow16840} from "./review.mjs";
import {enumerateLocal} from "./enumerate_original_equations.mjs";
const {pin}=new Function(fs.readFileSync(new URL("./integrity.js",import.meta.url),"utf8")+";return {pin};")();
const B=JSON.parse(fs.readFileSync(new URL("./inputs.json",import.meta.url),"utf8"));
const result=reviewLow16840(B,pin,enumerateLocal);
console.log(JSON.stringify(result,null,2));
process.exitCode=result.failed?1:0;
