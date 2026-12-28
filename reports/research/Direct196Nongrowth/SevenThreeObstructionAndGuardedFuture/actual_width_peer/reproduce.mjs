import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function pin(s){const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:createHash('sha256').update(b).digest('hex'),git_blob:createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};}
const expected={
  "input": {
    "bytes": 2790220,
    "sha256": "5ce44fe45d7b9c3d79643c9ee036b81071680c4629bd3d3dcf1f85a1d909d521",
    "git_blob": "e167134842db68e70a90a45a7b2e0423ec6ffdc4"
  },
  "checker": {
    "bytes": 54467,
    "sha256": "0ce2e9ad1daf21d60edba0b6f38226b5317898f09e0814aea01e101b717e07d0",
    "git_blob": "fac8a4113c93787b9379835f9a8d2cf339dc1eb5"
  },
  "report": {
    "bytes": 1181858,
    "sha256": "191d6cde5c4ce92829cd959204d47918a969c5ad015ed42fd979e5bdf9ae2ef3",
    "git_blob": "0c9d23b1623922687abe053eab25cc2173709d73"
  }
};
const input=readFileSync(new URL('./INPUT.json',import.meta.url),'utf8');
const checker=readFileSync(new URL('./check.js',import.meta.url),'utf8');
const saved=readFileSync(new URL('./REPORT.json',import.meta.url),'utf8');
for(const [kind,raw]of [['input',input],['checker',checker],['report',saved]]){if(JSON.stringify(pin(raw))!==JSON.stringify(expected[kind]))throw Error('Exact artifact mismatch: '+kind);}
const review=new Function(checker+'\nreturn reviewWidth27FollowingCorridor;')();
const first=JSON.stringify(review(JSON.parse(input)),null,2)+'\n';
const second=JSON.stringify(review(JSON.parse(input)),null,2)+'\n';
if(first!==second||first!==saved)throw Error('Complete report mismatch');
const result=JSON.parse(first);
process.stdout.write(JSON.stringify({status:result.status,metrics:result.metrics,whole_reports_equal:true,report:pin(first),native:0},null,2)+'\n');
