import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const d=path.dirname(new URL(import.meta.url).pathname);
const I={schema:'p196-prefix-room-namespace-review-inputs-v1',repair_packet:fs.readFileSync('/workspace/scratch/ab208c869d0b/research_cache/growing_seventeen_zero_prefix_room_native_input/actual_namespace_r1/SOURCE_PACKET.json','utf8'),failure_inputs:fs.readFileSync('/workspace/scratch/ab208c869d0b/research_cache/growing_seventeen_zero_prefix_room_actual_failure_review/INPUTS.json','utf8'),corrected_core_admission:fs.readFileSync('/workspace/scratch/ab208c869d0b/recovery/continuation253/ROOT_ADMISSION_254_R1.json','utf8')};
const raw=JSON.stringify(I,null,2)+'\n';
if(crypto.createHash('sha256').update(raw).digest('hex')!=='07576b20f250a651756ac85cf507ca020054672e655b6f20585f779fb0e69b51')throw new Error('Exact review inputs differ');
fs.writeFileSync(path.join(d,'INPUTS.json'),raw);
console.log(JSON.stringify({bytes:Buffer.byteLength(raw),sha256:'07576b20f250a651756ac85cf507ca020054672e655b6f20585f779fb0e69b51',assembled:true}));
