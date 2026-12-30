import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,'build_three_excludes_nine_ten.js'),'utf8');
const actual=new Function('input',code)(input);
const names={"generic_source":"GroupThreeCutEightThreeExcludesNineTen.lean.txt","generic_audit":"GroupThreeCutEightThreeExcludesNineTen.ImportedAudit.lean.txt","generic_metadata":"GroupThreeCutEightThreeExcludesNineTen.ENDPOINTS.json","actual_source":"GroupThreeCutEightActualThreeExcludesNineTen.lean.txt","actual_audit":"GroupThreeCutEightActualThreeExcludesNineTen.ImportedAudit.lean.txt","actual_metadata":"GroupThreeCutEightActualThreeExcludesNineTen.ENDPOINTS.json","provenance":"PROVENANCE.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file] of Object.entries(names)){const expected=fs.readFileSync(path.join(root,file),'utf8');if(actual[key]!==expected)throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
