const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const vm = require('node:vm');
const root = __dirname;
const index = JSON.parse(fs.readFileSync(path.join(root, 'METADATA_INPUT_INDEX.json'), 'utf8'));
function pin(b) { return {blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex'),sha256:crypto.createHash('sha256').update(b).digest('hex'),bytes:b.length}; }
function equalPin(a,b){return ['blob','sha256','bytes'].every(k=>a[k]===b[k]);}
const raw = new Map(), parsed = new Map(), identities = new Map();
for (const [key,spec] of Object.entries(index.mapping)){
 const f=path.join(root,spec.relative);if(!f.startsWith(root+'/')||fs.lstatSync(f).isSymbolicLink())throw Error('Unsafe metadata path');
 const data=fs.readFileSync(f),actual=pin(data);if(!equalPin(actual,spec.pin))throw Error('Metadata identity '+key);
 const text=data.toString('utf8');raw.set(key,text);identities.set(key,actual);
 try{parsed.set(key,JSON.parse(text));}catch{parsed.set(key,text);}
}
function load(key){if(Object.hasOwn(index.literal,key))return index.literal[key];if(key.endsWith('_text'))return raw.get(key.slice(0,-5));if(key.endsWith('_identity'))return identities.get(key.slice(0,-9));return parsed.get(key);}
const code=fs.readFileSync(path.join(root,index.validator.relative));if(!equalPin(pin(code),index.validator.pin))throw Error('Validator code identity');
const fn=new vm.Script('('+code.toString('utf8')+')').runInNewContext({});
let report;
try{report=fn(load,'v:');}catch(error){report={status:'FAIL_NATIVE_METADATA_QUALIFICATION',error:String(error),checks:error.checks||[]};}
report.validator=index.validator.pin;report.input_index=pin(fs.readFileSync(path.join(root,'METADATA_INPUT_INDEX.json')));
report.actual_metadata_files=raw.size;report.original_archive_requests=0;report.original_object_reads=0;report.compiler_calls=0;report.decoder_invocations=0;
const out=path.join(root,'NATIVE_METADATA_QUALIFICATION.json');fs.writeFileSync(out,JSON.stringify(report,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({status:report.status,checks:report.check_count||report.checks.length,failures:report.checks.filter(x=>!x.pass),pin:pin(fs.readFileSync(out))}));
if(report.status.startsWith('FAIL'))process.exitCode=1;
