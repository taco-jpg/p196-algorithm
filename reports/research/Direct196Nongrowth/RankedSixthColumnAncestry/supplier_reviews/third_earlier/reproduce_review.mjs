import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const [manifestPath,baseArg]=process.argv.slice(2);
if(!manifestPath)throw Error('Usage: node reproduce_review.mjs REPRODUCTION.json [directory]');
const r=JSON.parse(fs.readFileSync(manifestPath,'utf8')),base=baseArg||path.dirname(manifestPath);
function pin(s){const b=Buffer.from(s,'utf8');return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')};}
function matches(a,b){return ['bytes','sha256','git_blob'].every(k=>a[k]===b[k]);}
function read(a){const s=fs.readFileSync(path.join(base,a.path),'utf8');if(!matches(pin(s),a))throw Error('Artifact pin mismatch: '+a.path);return s;}
const inputRaw=r.input.parts.map(read).join('');
if(!matches(pin(inputRaw),r.input.whole))throw Error('Joined input mismatch');
const report=new Function(read(r.checker))()(JSON.parse(inputRaw)),raw=JSON.stringify(report,null,2)+'\n';
if(raw!==read(r.report))throw Error('Whole independent report differs');
if(report.passed!==319||report.findings_count!==22||report.failed!==0)throw Error('Unexpected review counts');
process.stdout.write(JSON.stringify({status:'PASS_EXACT_WHOLE_REPORT',report:pin(raw),passed:319,findings:22,native:0,provider_originals:0,refs:0},null,2)+'\n');
