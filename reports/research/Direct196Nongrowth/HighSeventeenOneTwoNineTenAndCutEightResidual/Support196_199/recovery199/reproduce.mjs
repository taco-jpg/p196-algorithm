import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,'build_three_four_sixteen_zero_no_eight.js'),'utf8');
const actual=new Function('input',code)(input);
const names={"generic_source":"GroupThreeCutEightThreeFourSixteenZeroNoEight.lean.txt","actual_source":"GroupThreeCutEightActualThreeFourSixteenZeroNoEight.lean.txt","generic_audit":"GroupThreeCutEightThreeFourSixteenZeroNoEight.ImportedAudit.lean.txt","generic_metadata":"GroupThreeCutEightThreeFourSixteenZeroNoEight.ENDPOINTS.json","actual_audit":"GroupThreeCutEightActualThreeFourSixteenZeroNoEight.ImportedAudit.lean.txt","actual_metadata":"GroupThreeCutEightActualThreeFourSixteenZeroNoEight.ENDPOINTS.json","provenance":"PROVENANCE.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file]of Object.entries(names)){if(actual[key]!==fs.readFileSync(path.join(root,file),'utf8'))throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
