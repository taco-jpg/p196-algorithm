const fs=require("fs"),path=require("path"),read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const s=read("evidence_utilities.js"),U=new Function(s+"\nreturn makeEvidenceUtilities;")()(),G=new Function(s+"\nreturn defsGitBlob;")();
const check=new Function(read("check_source.js")+"\nreturn checkElevenZero;")();
const r=check(JSON.parse(read("INPUTS.json")),U,G);process.stdout.write(JSON.stringify(r,null,2)+"\n");if(r.checks_failed)process.exitCode=1;
