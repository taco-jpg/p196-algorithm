import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
const input=JSON.parse(read('BUILD_INPUTS.json'));
const build=new Function(read('build_source.js'))();
const check=new Function(read('check_source.js'))();
const out=build(input), report=check(input,out);
const expected={
 generic_source:'generic/OlderThirdBranchSixthFrontier.lean.txt',
 generic_audit:'generic/ImportedAudit.lean.txt',
 actual_source:'actual/ActualElevenOlderThirdSixthFrontier.lean.txt',
 actual_audit:'actual/ImportedAudit.lean.txt',
 generic_metadata_raw:'generic/ENDPOINTS.json',
 actual_metadata_raw:'actual/ENDPOINTS.json'
};
for(const [key,file] of Object.entries(expected))if(out[key]!==read(file))throw Error('Output differs: '+file);
if(JSON.stringify(report,null,2)+'\n'!==read('AUTHOR_CHECKS.json'))throw Error('Author report differs');
process.stdout.write(JSON.stringify({status:'PASS',checks:report.passed,findings:report.findings_count,whole_report_byte_equal:true,all_six_outputs_byte_equal:true})+'\n');
