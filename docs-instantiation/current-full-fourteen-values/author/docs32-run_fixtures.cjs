const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const root = '/workspace/p196-root301-work/docs32/current-source';
const read = name => fs.readFileSync(path.join(root,name),'utf8');
const pin = value => { const b=Buffer.from(value); return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')}; };
const expected = JSON.parse(read('authoring.json')).identities;
const names = {helper:'docs32_bind.js',tests:'test_docs32_bind.js',docs:'docs32-correspondence.template.json',normalized:'docs32-normalized.template.json',contract:'existing-native-value-contract.json',partition:'existing-partition-contract.json',synthetic_values:'native-values.synthetic.json'};
for (const [role,name] of Object.entries(names)) {
  const got=pin(read(name));
  for(const key of ['bytes','sha256','git_blob']) if(got[key]!==expected[role][key]) throw new Error('Exact source identity differs: '+role);
}
const api = new Function(read(names.helper))();
const suite = new Function(read(names.tests))();
const input = Object.fromEntries(['docs','normalized','contract','partition'].map(k=>[k,read(names[k])]));
input.values=read(names.synthetic_values); input.combined_carrier=null;
suite(api,input,null,async update=>{console.log(JSON.stringify(update));}).then(result=>{
  const body=JSON.stringify(result,null,2)+'\n';
  fs.writeFileSync(path.join(root,'fixture-result.json'),body,{flag:'wx'});
  console.log(JSON.stringify({status:result.status,cases:result.case_count,checks:result.check_count,identity:pin(body),real_native_values_bound:result.real_runtime_fields_bound}));
}).catch(error=>{console.error(error.stack);process.exitCode=1;});
