import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,'build_fifteen_two_six_no_eight.js'),'utf8');
const actual=new Function('input',code)(input);
const names={"core_source":"GrowingZeroZeroSixteenZeroFifteenTwoSixNoEight.lean.txt","core_audit":"GrowingZeroZeroSixteenZeroFifteenTwoSixNoEight.ImportedAudit.lean.txt","core_metadata":"GrowingZeroZeroSixteenZeroFifteenTwoSixNoEight.ENDPOINTS.json","consumer_source":"GroupThreeMatchedSevenThreeFourSixteenZeroFifteenTwoSixNoEight.lean.txt","consumer_audit":"GroupThreeMatchedSevenThreeFourSixteenZeroFifteenTwoSixNoEight.ImportedAudit.lean.txt","consumer_metadata":"GroupThreeMatchedSevenThreeFourSixteenZeroFifteenTwoSixNoEight.ENDPOINTS.json","provenance":"PROVENANCE.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file]of Object.entries(names)){if(actual[key]!==fs.readFileSync(path.join(root,file),'utf8'))throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
