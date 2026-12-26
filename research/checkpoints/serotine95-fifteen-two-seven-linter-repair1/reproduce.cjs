const fs=require('fs'); const path=require('path');
const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8');
const U=new Function(read('evidence_utilities.js')+'\nreturn makeEvidenceUtilities;')()();
const G=new Function(read('evidence_utilities.js')+'\nreturn defsGitBlob;')();
const check=new Function(read('check_repair.js')+'\nreturn verifyFifteenLintRepair;')();
const out=check(JSON.parse(read('AUTHOR_INPUTS.json')),U,G);
console.log(JSON.stringify(out,null,2)); if(out.checks_failed) process.exitCode=1;
