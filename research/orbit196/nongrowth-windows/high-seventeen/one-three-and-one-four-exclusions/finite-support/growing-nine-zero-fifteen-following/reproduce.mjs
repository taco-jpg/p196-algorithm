import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,'build_three_fifteen_next.js'),'utf8');
const actual=new Function('input',code)(input);
const names={"core_source":"GrowingNineZeroFifteenFollowing.lean.txt","core_audit":"GrowingNineZeroFifteenFollowing.ImportedAudit.lean.txt","core_metadata":"GrowingNineZeroFifteenFollowing.ENDPOINTS.json","consumer_source":"GroupThreeMatchedSevenThreeFifteenNext.lean.txt","consumer_audit":"GroupThreeMatchedSevenThreeFifteenNext.ImportedAudit.lean.txt","consumer_metadata":"GroupThreeMatchedSevenThreeFifteenNext.ENDPOINTS.json","provenance":"PROVENANCE.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file] of Object.entries(names)){const expected=fs.readFileSync(path.join(root,file),'utf8');if(actual[key]!==expected)throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
