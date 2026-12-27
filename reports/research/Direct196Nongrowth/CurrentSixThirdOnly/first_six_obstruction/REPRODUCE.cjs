"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const here=__dirname;
const inputPath=process.argv[2]||path.join(here,"AUTHOR_INPUTS.json");
const outputDir=process.argv[3]||path.join(here,"reproduced");
const input=JSON.parse(fs.readFileSync(inputPath,"utf8"));
const checker=fs.readFileSync(path.join(here,"AUTHOR_CHECKER.js"),"utf8");
const build=new Function(checker+";return build;")();
const first=build(input),second=build(JSON.parse(JSON.stringify(input)));
const pins={};
for(const [name,text] of Object.entries(first)){
  if(text!==second[name])throw Error("Two DATA reconstructions differ: "+name);
  const bytes=Buffer.from(text,"utf8");
  pins[name]={bytes:bytes.length,sha256:crypto.createHash("sha256").update(bytes).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+bytes.length+"\0"),bytes])).digest("hex")};
}
fs.mkdirSync(outputDir,{recursive:true});
for(const [name,text] of Object.entries(first)){
  const dest=path.join(outputDir,name);
  if(fs.existsSync(dest)){
    if(fs.readFileSync(dest,"utf8")!==text)throw Error("Refusing to overwrite different existing file: "+dest);
  }else fs.writeFileSync(dest,text,"utf8");
}
const report=JSON.parse(first["AUTHOR_REPORT.json"]);
process.stdout.write(JSON.stringify({status:report.status,checks:report.checks,findings:report.findings_count,outputs:pins,native:0},null,2)+"\n");
