'use strict';
const fs=require('fs'),path=require('path'),crypto=require('crypto'),zlib=require('zlib');
const root=process.argv[2]||__dirname,p=JSON.parse(fs.readFileSync(path.join(root,'STATE.json'),'utf8'));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
let encoded='';for(const part of p.encoding.parts){const b=fs.readFileSync(path.join(root,part.file));if(b.length!==part.bytes||sha(b)!==part.sha256)throw Error('Part mismatch');encoded+=b.toString('utf8').trim();}
const c=Buffer.from(encoded,'base64');if(c.length!==p.encoding.compressed.bytes||sha(c)!==p.encoding.compressed.sha256)throw Error('Compressed state mismatch');
const b=zlib.gunzipSync(c);if(b.length!==p.bytes||sha(b)!==p.sha256)throw Error('Full state mismatch');
const s=JSON.parse(b);if(s.current_checkpoint_version!==176||!s.latest_v175||!s.latest_v176)throw Error('Missing history');
const destination=path.join(root,p.complete_file);if(fs.existsSync(destination)){if(!fs.readFileSync(destination).equals(b))throw Error('Existing state differs');}else fs.writeFileSync(destination,b);
console.log(JSON.stringify({status:'PASS_COMPLETE_V176_STATE_RECOVERY',bytes:b.length,sha256:p.sha256,version:176,new_admission:s.latest_v176.admission.commit}));
