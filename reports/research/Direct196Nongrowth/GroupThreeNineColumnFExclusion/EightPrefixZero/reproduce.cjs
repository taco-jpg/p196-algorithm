"use strict";
const fs=require("node:fs"),path=require("node:path");
const[mode,programPath,inputPath,outDir]=process.argv.slice(2);
if(!["build","review","analyze"].includes(mode))throw Error("mode");
const fn=new Function(fs.readFileSync(programPath,"utf8")+";return "+mode+";")();
const result=fn(JSON.parse(fs.readFileSync(inputPath,"utf8")));
if(mode!=="build"){process.stdout.write(JSON.stringify(result,null,2)+"\n");}
else{
 if(!outDir)throw Error("build output directory");
 fs.mkdirSync(outDir,{recursive:true});
 const names={source:"GroupThreeEightPrefixBackZeroFuture.lean.txt",audit:"ImportedAudit.lean.txt",endpoints:"ENDPOINTS.json",ledger:"FRAME_LEDGER.json",note:"NOTE.md"};
 for(const[k,x]of Object.entries(result))fs.writeFileSync(path.join(outDir,names[k]),x.raw);
 process.stdout.write(JSON.stringify(Object.fromEntries(Object.entries(result).map(([k,x])=>[k,x.pin])),null,2)+"\n");
}
