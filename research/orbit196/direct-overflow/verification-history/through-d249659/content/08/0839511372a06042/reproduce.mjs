import { readFileSync } from 'node:fs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const review=(new Function('return ('+read('peer_check.js')+')'))();
const hash=(new Function('return ('+read('byte_identity.js')+')'))();
const actual=review(JSON.parse(read('inputs.json')),hash);
const expected=JSON.parse(read('report.json'));
for(const key of ['checks','passed','failed','scalar','provider_project_edges','target_project_edges']) {
  if(JSON.stringify(actual[key])!==JSON.stringify(expected[key]))throw new Error('Reproduction differs: '+key);
}
console.log(JSON.stringify({status:actual.status,passed:actual.passed,failed:actual.failed,native_actions:0}));
