import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,'amend_audit_scope.js'),'utf8');
const actual=new Function('input',code)(input);
const names={"generic_source":"GroupThreeCutEightThreeFourFourteenFollowing.lean.txt","generic_audit":"GroupThreeCutEightThreeFourFourteenFollowing.ImportedAudit.lean.txt","generic_metadata":"GroupThreeCutEightThreeFourFourteenFollowing.ENDPOINTS.json","actual_source":"GroupThreeCutEightActualThreeFourFourteenFollowing.lean.txt","actual_audit":"GroupThreeCutEightActualThreeFourFourteenFollowing.ImportedAudit.lean.txt","actual_metadata":"GroupThreeCutEightActualThreeFourFourteenFollowing.ENDPOINTS.json","corrected_builder":"build_four_fourteen_following.audit_scope_r1.js","report":"AUTHOR_REVIEW.json"};
for(const [key,file] of Object.entries(names)){if(actual[key]!==fs.readFileSync(path.join(root,file),'utf8'))throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
