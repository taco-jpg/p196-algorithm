const fs=require('fs');const path=require('path');const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8');
const U=new Function(read('evidence_utilities.js')+'\nreturn makeEvidenceUtilities;')()();const G=new Function(read('evidence_utilities.js')+'\nreturn defsGitBlob;')();
const fn=new Function(read('review_controls.js')+'\nreturn reviewNineFourIntakeControls;')();const report=fn(JSON.parse(read('REVIEW_INPUTS.json')),U,G);console.log(JSON.stringify(report,null,2));if(report.checks_failed)process.exitCode=1;
