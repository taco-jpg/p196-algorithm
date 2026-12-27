import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const root=path.resolve(process.argv[2]||'.');
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
const pin=s=>{
 const b=Buffer.from(s,'utf8');
 return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),
 git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};
};
const equal=(a,b,label)=>{if(a!==b)throw Error(label+' whole bytes differ');};
const json=x=>JSON.stringify(x,null,2)+'\n';
const inputRaw=read('BUILD_INPUTS.json'),input=JSON.parse(inputRaw);
const build=new Function(read('build_source.js'))();
const built=build(input);
const check=new Function(read('check_source.js'))();
const report=check(input,built);
const output={
 'generic/OlderThirdGrowingSixth.lean.txt':built.generic_source,
 'generic/ImportedAudit.lean.txt':built.generic_audit,
 'generic/ENDPOINTS.json':built.generic_metadata_raw,
 'actual/ActualElevenOlderThirdGrowingSixth.lean.txt':built.actual_source,
 'actual/ImportedAudit.lean.txt':built.actual_audit,
 'actual/ENDPOINTS.json':built.actual_metadata_raw,
 'AUTHOR_CHECKS.json':json(report)
};
for(const [p,s]of Object.entries(output))equal(read(p),s,p);
const recipe=JSON.parse(read('REPRODUCTION.json'));
for(const [file,key]of [['BUILD_INPUTS.json','input'],['build_source.js','builder'],['check_source.js','checker'],['AUTHOR_CHECKS.json','report']]){
 const got=pin(read(file)),expected=recipe[key];
 for(const k of ['bytes','sha256','git_blob'])if(got[k]!==expected[k])throw Error(file+' '+k);
}
if(report.failed!==0||report.passed!==recipe.expected_checks||report.findings_count!==recipe.expected_findings)throw Error('report counts');
console.log(json({status:'PASS_EXACT_DATA_REPRODUCTION',checks:report.passed,findings:report.findings_count,
 outputs:Object.fromEntries(Object.entries(output).map(([p,s])=>[p,pin(s)])),
 native:0,provider_original:0,refs:0}));
