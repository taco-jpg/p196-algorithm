// Node: node reproduce.mjs PATH_TO_DIRECTORY_OF_EXACT_BLOB_TEXTS
// Each input filename is its literal 40-character Git blob ID from INPUT_REFERENCES.json.
import fs from "node:fs";
import path from "node:path";
const dir=process.argv[2];
const manifest=JSON.parse(fs.readFileSync(path.join(dir,"INPUT_REFERENCES.json"),"utf8"));
const read=k=>fs.readFileSync(path.join(dir,manifest[k]),"utf8");
const parsed=k=>JSON.parse(read(k));
const code=fs.readFileSync(path.join(dir,"peer_check.js"),"utf8");
const x={source:read("source"),audit:read("audit"),plan:parsed("plan"),origin:parsed("origin"),origin_text:read("origin"),contracts:parsed("contracts"),apis:parsed("apis"),provider_sources:parsed("accepted_source_snapshot").provider_sources};
const out=new Function(read("integrity_utility")+"\n"+code+"\nreturn check103119Peer(arguments[0]);")(x);
process.stdout.write(JSON.stringify(out,null,2)+"\n");
if(out.failed)process.exitCode=1;
