import fs from "node:fs";
import {reviewSharedFifths} from "./review.mjs";
import {enumerateSharedFifths} from "./enumerate_shared_fifths.mjs";
const {pin}=new Function(fs.readFileSync(new URL("./integrity.js",import.meta.url),"utf8")+";return {pin};")();
const B=JSON.parse(fs.readFileSync(new URL("./inputs.json",import.meta.url),"utf8"));
const result=reviewSharedFifths(B,pin,enumerateSharedFifths);
console.log(JSON.stringify(result,null,2));
process.exitCode=result.failed?1:0;
