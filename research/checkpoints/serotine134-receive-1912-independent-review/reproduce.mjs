import { readFile } from "node:fs/promises";
const root=new URL(".",import.meta.url);
const readText=path=>readFile(new URL(path,root),"utf8");
const core=await readText("reproduce_core.js");
const result=await Function(core+";return reproduceReceiverReview;")()(readText);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
