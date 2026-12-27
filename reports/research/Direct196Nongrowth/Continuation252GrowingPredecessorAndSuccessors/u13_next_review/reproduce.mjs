import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {fileURLToPath} from 'node:url';
const root=path.dirname(fileURLToPath(import.meta.url));
const expected={
  "inputs": {
    "bytes": 818431,
    "sha256": "ea83ab3b1864fb2c8c41c7e3711c10f5cae340acce7cf44290b708e0ef312af8",
    "git_blob": "42ebecd99b34c31265015c76324abfbc444a95fd"
  },
  "checker": {
    "bytes": 28529,
    "sha256": "270110378f0c4afc5edb712691fca229af174bb054d57fc03321d118314545f4",
    "git_blob": "55d641fdf712fea9c618d2bebc26f77e8e1fb212"
  },
  "report": {
    "bytes": 47134,
    "sha256": "2fdf7a46db8fa71eb162656d8529e2f1a17adc3c9bbdacd6478829643e56718d",
    "git_blob": "2e8579ce959175c4a7ae0d7163cc4053e1ef1649"
  }
};
function pin(text){const b=Buffer.from(text,'utf8');return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length,'utf8')).update(Buffer.from([0])).update(b).digest('hex')};}
function requireEqual(a,b,label){if(JSON.stringify(a)!==JSON.stringify(b))throw new Error(label);}
const inputText=fs.readFileSync(path.join(root,'INPUTS.json'),'utf8');
const checker=fs.readFileSync(path.join(root,'review_source.js'),'utf8');
const original=fs.readFileSync(path.join(root,'REVIEW.json'),'utf8');
requireEqual(pin(inputText),expected.inputs,'inputs pin');requireEqual(pin(checker),expected.checker,'checker pin');requireEqual(pin(original),expected.report,'prior report pin');
const report=new Function('input',checker)(JSON.parse(inputText));
const raw=JSON.stringify(report,null,2)+'\n';
if(raw!==original)throw new Error('Whole report differs');
requireEqual(pin(raw),expected.report,'whole generated report');
if(report.check_count!==204||report.finding_count!==18)throw new Error('Review counts');
const receipt={schema:'p196-paired-thirteen-next-independent-local-reproduction-v1',status:'PASS',node_version:process.version,inputs:pin(inputText),checker:pin(checker),report:pin(raw),checks:report.check_count,findings:report.finding_count,whole_report_equal:true,native:0,provider_original_acquisitions:0,refs:0};
const out=JSON.stringify(receipt,null,2)+'\n';fs.writeFileSync(path.join(root,'LOCAL_REPRODUCTION.json'),out);if(fs.readFileSync(path.join(root,'LOCAL_REPRODUCTION.json'),'utf8')!==out)throw new Error('Receipt readback');
console.log(JSON.stringify({status:receipt.status,checks:report.check_count,findings:report.finding_count,report:pin(raw),receipt:pin(out),node_version:process.version}));
