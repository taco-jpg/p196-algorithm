import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const root=path.resolve(process.argv[2]||'.'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const json=x=>JSON.stringify(x,null,2)+'\n';
const pin=s=>{const b=Buffer.from(s,'utf8');return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const input=JSON.parse(read('BUILD_INPUTS.json')),build=new Function(read('build_source.js'))(),check=new Function(read('check_source.js'))();
const b=build(input),report=check(input,b),recipe=JSON.parse(read('REPRODUCTION.json'));
const outputs={
'generic/OlderThirdEarlierHistoryCuts.lean.txt':b.genericSource,
'generic/ImportedAudit.lean.txt':b.genericAudit,
'generic/ENDPOINTS.json':b.genericMetadataRaw,
'actual/ActualElevenOlderThirdEarlierHistory.lean.txt':b.actualSource,
'actual/ImportedAudit.lean.txt':b.actualAudit,
'actual/ENDPOINTS.json':b.actualMetadataRaw,
'AUTHOR_CHECKS.json':json(report)};
for(const[p,s]of Object.entries(outputs))if(read(p)!==s)throw Error(p+' whole bytes differ');
for(const[p,key]of [['BUILD_INPUTS.json','input'],['build_source.js','builder'],['check_source.js','checker'],['AUTHOR_CHECKS.json','report']]){
const got=pin(read(p));for(const k of ['bytes','sha256','git_blob'])if(got[k]!==recipe[key][k])throw Error(p+' '+k);}
if(report.failed!==0||report.passed!==recipe.expected_checks||report.findings_count!==recipe.expected_findings)throw Error('Report counts');
console.log(json({status:'PASS_EXACT_SOURCE_DATA_REPRODUCTION',checks:report.passed,findings:report.findings_count,outputs:Object.fromEntries(Object.entries(outputs).map(([p,s])=>[p,pin(s)])),native:0,provider_original:0,refs:0}));
