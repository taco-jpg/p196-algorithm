import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const [manifestPath,baseArg]=process.argv.slice(2);
if(!manifestPath)throw Error('Usage: node run_reproduction.mjs REPRODUCTION.json [directory]');
const r=JSON.parse(fs.readFileSync(manifestPath,'utf8')),base=baseArg||path.dirname(manifestPath);
function pin(s){const b=Buffer.from(s,'utf8');return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')};}
function samePin(actual,expected){return ['bytes','sha256','git_blob'].every(k=>actual[k]===expected[k]);}
function read(a){const s=fs.readFileSync(path.join(base,a.path),'utf8');if(!samePin(pin(s),a))throw Error('Artifact pin mismatch: '+a.path);return s;}
const inputRaw=r.input.parts.map(read).join('');
if(!samePin(pin(inputRaw),r.input.whole))throw Error('Joined input mismatch');
const code=read(r.artifacts.builder),result=new Function(code)()(JSON.parse(inputRaw));
const actualManifest=JSON.stringify(result.manifest,null,2)+'\n',actualValidation=JSON.stringify(result.validation_report,null,2)+'\n';
if(actualManifest!==read(r.expected.manifest)||actualValidation!==read(r.expected.validation))throw Error('Whole output differs');
if(result.validation_report.checks!==674||result.validation_report.failed!==0)throw Error('Unexpected validation scope');
process.stdout.write(JSON.stringify({status:'PASS_EXACT_WHOLE_DATA_REPRODUCTION',manifest:pin(actualManifest),validation:pin(actualValidation),checks:674,native:0,provider_originals:0,refs:0},null,2)+'\n');
