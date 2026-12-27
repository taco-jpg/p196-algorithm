import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:createHash('sha256').update(b).digest('hex'),git_blob:createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const manifest=JSON.parse(read('REPRODUCTION.json'));
for(const f of manifest.files){const p=pin(read(f.path));if(['bytes','sha256','git_blob'].some(k=>p[k]!==f.pin[k]))throw Error('Pin mismatch: '+f.path);}
const build=new Function(read('build.js')+';return build;')(),input=JSON.parse(read('BUILD_INPUT.json'));
const a=build(input),b=build(input);
if(JSON.stringify(a)!==JSON.stringify(b))throw Error('Builds differ');
for(const[k,p]of Object.entries(manifest.build_outputs))if(a[k].raw!==read(p))throw Error('Build mismatch: '+k);
const review=new Function(read('review.js')+';return review;')(),ri=JSON.parse(read('REVIEW_INPUT.json'));
const r1=JSON.stringify(review(ri),null,2)+'\n',r2=JSON.stringify(review(ri),null,2)+'\n';
if(r1!==r2||r1!==read('AUTHOR_AND_RAY_REVIEW.json'))throw Error('Report mismatch');
process.stdout.write(r1);
