import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const base=process.argv[2]||'.';
const read=n=>fs.readFileSync(path.join(base,n),'utf8');
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
function assemble(file,locate){const m=JSON.parse(read(file));const s=m.parts.map(p=>{const t=read(locate(p)),h=pin(t);for(const k of ['bytes','sha256','git_blob'])if(h[k]!==p[k])throw Error(file+' part '+p.index+' '+k);return t;}).join('');for(const k of ['bytes','sha256','git_blob'])if(pin(s)[k]!==m.whole[k])throw Error(file+' whole '+k);return s;}
function run(code,name,input,report){const f=new Function(read(code)+'\nreturn '+name+';')();const a=JSON.stringify(f(input),null,2)+'\n',b=JSON.stringify(f(input),null,2)+'\n';if(a!==b||a!==read(report))throw Error(report+' whole mismatch');return JSON.parse(a);}
const core=run('PeerChecker.js','reviewActualThreeOlder24',assemble('PeerInputManifest.json',p=>'input/'+p.name),'PeerReport.json');
const binding=run('binding/ParentBindingChecker.js','bindCurrentParent',assemble('binding/ParentInputManifest.json',p=>p.path),'binding/ParentBindingReport.json');
console.log(JSON.stringify({status:'PASS_SOURCE_ONLY_UNCOMPILED',checks:core.checks,findings:core.findings,separate_parent_binding_checks:binding.checks,source:core.source,audit:core.audit,native:false}));
