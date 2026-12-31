#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root = process.argv[2] || "/workspace/library-files/p196-root114-cp162-343-provider-recovery-5c8c105226cc";
const pin = input => {
  const b = Buffer.isBuffer(input) ? input : Buffer.from(input,"utf8");
  return {bytes:b.length,
    sha256:crypto.createHash("sha256").update(b).digest("hex"),
    blob:crypto.createHash("sha1").update(Buffer.concat([
      Buffer.from("blob "+b.length+String.fromCharCode(0),"utf8"),b])).digest("hex")};
};
const indexText=fs.readFileSync(path.join(root,"index.json"),"utf8");
const indexPin={"bytes":55585,"sha256":"8d9554d237a9a3fa965537f24b5c5301b4564c601235d785bb69d05a11896058","blob":"7a439c034a2e3146f956e30b15a0dae624384459"};
if(JSON.stringify(pin(indexText))!==JSON.stringify(indexPin))throw Error("index pin");
const index=JSON.parse(indexText);
const files=Object.fromEntries(index.input_files.map(r=>[r.relative_path,r]));
const B={},expected={};
for(const[k,rel]of Object.entries(index.input_keys)){
  B[k]=fs.readFileSync(path.join(root,rel),"utf8");expected[k]=files[rel];
}
const checkerText=fs.readFileSync(path.join(root,"authority_check.mjs"),"utf8");
if(JSON.stringify(pin(checkerText))!==JSON.stringify(index.static_check.checker))throw Error("checker pin");
const check=new Function(checkerText+";return verifyCustody;")();
const result=check(B,expected,pin);
fs.writeFileSync(path.join(root,"custody_check_rerun.json"),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result.summary));
