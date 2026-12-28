import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {check} from "./check_source.mjs";
const I=JSON.parse(readFileSync(new URL("./INPUTS.json",import.meta.url),"utf8"));
function H(text){const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
const result=check(I.texts,I.metadata,H);
if(result.checks_failed)throw Error(JSON.stringify(result));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
