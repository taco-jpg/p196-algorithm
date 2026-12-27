import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,"build_three_four_fourteen_following.js"),'utf8');
const actual=new Function('input',code)(input);
const names={"generic_source":"GroupThreeCutEightThreeFourFourteenFollowing.lean.txt","actual_source":"GroupThreeCutEightActualThreeFourFourteenFollowing.lean.txt","generic_audit":"GroupThreeCutEightThreeFourFourteenFollowing.ImportedAudit.lean.txt","generic_metadata":"GroupThreeCutEightThreeFourFourteenFollowing.ENDPOINTS.json","actual_audit":"GroupThreeCutEightActualThreeFourFourteenFollowing.ImportedAudit.lean.txt","actual_metadata":"GroupThreeCutEightActualThreeFourFourteenFollowing.ENDPOINTS.json","provenance":"PROVENANCE.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file] of Object.entries(names)){const expected=fs.readFileSync(path.join(root,file),'utf8');if(actual[key]!==expected)throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
