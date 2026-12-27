import fs from 'node:fs';
import crypto from 'node:crypto';
const [manifestPath,outPath]=process.argv.slice(2);if(!manifestPath||!outPath)throw Error('Usage: node reproduce.mjs REPRODUCTION.json REPLAY.json');
const m=JSON.parse(fs.readFileSync(manifestPath,'utf8'));if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(m.entrypoint))throw Error('Invalid entrypoint');
function read(name){const s=fs.readFileSync(name,'utf8'),p=m.files[name];if(!p)throw Error('Missing pin '+name);const bytes=Buffer.from(s,'utf8');if(bytes.length!==p.bytes||crypto.createHash('sha256').update(bytes).digest('hex')!==p.sha256)throw Error('Pin mismatch '+name);return s;}
const code=read('PROGRAM.js'),input=JSON.parse(read('INPUTS.json')),expected=read('REPORT.json');
const run=()=>new Function(code+'\nreturn '+m.entrypoint+';')()(JSON.parse(JSON.stringify(input)));
const a=JSON.stringify(run(),null,2)+'\n',b=JSON.stringify(run(),null,2)+'\n';
if(a!==b||a!==expected||!JSON.parse(a).passed)throw Error('Whole output mismatch or failed checks');
fs.writeFileSync(outPath,a);console.log(JSON.stringify({passed:true,whole_reports_identical:true,bytes:Buffer.byteLength(a),sha256:crypto.createHash('sha256').update(a).digest('hex'),native:false}));
