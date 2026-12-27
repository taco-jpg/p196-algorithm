import { readFile } from "node:fs/promises";
const read=path=>readFile(new URL(path,import.meta.url),"utf8");
const fn=new Function(await read("reproduce_from_texts.js")+"\nreturn reproduceJointReview;")();
const result=await fn(read);
const expected=JSON.parse(await read("REPRODUCTION.json"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Reproduction summary mismatch");
process.stdout.write(JSON.stringify(result)+"\n");
