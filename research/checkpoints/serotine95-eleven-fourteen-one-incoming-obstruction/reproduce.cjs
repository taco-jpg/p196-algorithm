const fs=require("fs"),path=require("path");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const u=read("evidence_utilities.js");
const U=new Function(u+"\nreturn makeEvidenceUtilities;")()(),G=new Function(u+"\nreturn defsGitBlob;")();
const check=new Function(read("check_source.js")+"\nreturn checkElevenOne;")();
const r=check(JSON.parse(read("AUTHOR_INPUTS.json")),U,G);
process.stdout.write(JSON.stringify(r,null,2)+"\n");
if(r.checks_failed)process.exitCode=1;
