const fs=require('fs'),path=require('path'),vm=require('vm'),crypto=require('crypto');
const root=path.resolve(__dirname,'../root-three-zero-pair-source-review'),review=path.join(root,'review'),T=n=>fs.readFileSync(path.join(review,n),'utf8');
const c=vm.createContext({});vm.runInContext(T('HASH_HELPERS.js'),c);vm.runInContext(T('INDEPENDENT_DATA_CHECKER.js'),c);
c.input=JSON.parse(T('INDEPENDENT_INPUT.json'));
const result=vm.runInContext('verifyPair54(input,{pins,canon,treeFromFiles,gitTreeHash})',c),body=JSON.stringify(result,null,2)+'\n',expected=T('INDEPENDENT_DATA_CHECKS.json');
if(body!==expected)throw Error('Whole exact independent source report differs');
if(result.check_count!==689||result.failed)throw Error('Independent source checks failed');
fs.writeFileSync(path.join(root,'ROOT_REPRODUCED_DATA_CHECKS.json'),body);
console.log(JSON.stringify({status:result.status,check_count:result.check_count,failed:result.failed,whole_report_exact:true,bytes:Buffer.byteLength(body),sha256:crypto.createHash('sha256').update(body).digest('hex')}));
