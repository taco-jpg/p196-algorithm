import fs from 'node:fs';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const U=new Function(read('./evidence_utilities.js')+'\nreturn makeEvidenceUtilities;')()();
const G=new Function(read('./evidence_utilities.js')+'\nreturn defsGitBlob;')();
const P=new Function(read('./python_regions.js')+'\nreturn pythonRegions;')();
const verify=new Function(read('./verify_control.js')+'\nreturn reviewSix;')();
const result=verify(JSON.parse(read('./REVIEW_INPUTS.json')),U,G,P);
console.log(JSON.stringify(result,null,2));
if(result.checks_failed)process.exitCode=1;
