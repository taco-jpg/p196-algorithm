const fs=require("node:fs");
const path=require("node:path");
const base=process.argv[2]||".";
const index=JSON.parse(fs.readFileSync(path.join(base,"DATA_INDEX.json"),"utf8"));
const head=JSON.parse(fs.readFileSync(path.join(base,"HEADER.json"),"utf8"));
head.joins=index.files.filter(f=>f.count!==null).flatMap(f=>JSON.parse(fs.readFileSync(path.join(base,f.path),"utf8")));
process.stdout.write(JSON.stringify(head)+"\n");
