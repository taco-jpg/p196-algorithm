import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),'utf8');
const build=eval('('+read('build_r1.js')+')');
const result=build(JSON.parse(read('INPUTS.json')));
for(const [name,key] of [['SOURCE_PACKET.json','packet'],['AUTHOR_CHECKS.json','report'],['NongrowingConditionalPreviousColumn.lean.txt','source'],['SOURCE_REPAIR.json','delta']]){
 if(read(name)!==result[key])throw Error('Whole-byte mismatch: '+name);
}
console.log(JSON.stringify({status:'PASS_WHOLE_BYTE_REPRODUCTION',checks:JSON.parse(result.report).passed,findings:JSON.parse(result.report).findings_count,native:0}));
