import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const input=JSON.parse(fs.readFileSync(path.join(root,'BUILD_INPUTS.json'),'utf8'));
const code=fs.readFileSync(path.join(root,'build_three_four_thirteen_future_ports.js'),'utf8');
const actual=new Function('input',code)(input);
const names={"generic_source":"GroupThreeCutEightThreeFourThirteenFuturePorts.lean.txt","actual_source":"GroupThreeCutEightActualThreeFourThirteenFuturePorts.lean.txt","generic_audit":"GroupThreeCutEightThreeFourThirteenFuturePorts.ImportedAudit.lean.txt","generic_metadata":"GroupThreeCutEightThreeFourThirteenFuturePorts.ENDPOINTS.json","actual_audit":"GroupThreeCutEightActualThreeFourThirteenFuturePorts.ImportedAudit.lean.txt","actual_metadata":"GroupThreeCutEightActualThreeFourThirteenFuturePorts.ENDPOINTS.json","provenance":"PROVENANCE.json","report":"AUTHOR_REVIEW.json"};
for(const [key,file]of Object.entries(names)){if(actual[key]!==fs.readFileSync(path.join(root,file),'utf8'))throw Error('whole output mismatch: '+file);}
process.stdout.write(JSON.stringify({status:'PASS',whole_outputs:Object.keys(names).length,checks:JSON.parse(actual.report).checks,findings:JSON.parse(actual.report).findings})+'\n');
