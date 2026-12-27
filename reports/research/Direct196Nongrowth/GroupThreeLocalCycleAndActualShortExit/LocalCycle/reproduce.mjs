import fs from 'node:fs/promises';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
const root=process.argv[2]??'.';
const read=name=>fs.readFile(path.join(root,name),'utf8');
const manifest=JSON.parse(await read('REPRODUCTION.json'));
for(const f of manifest.files){
  const raw=await read(f.name),bytes=Buffer.from(raw,'utf8');
  assert.equal(bytes.length,f.bytes,f.name+' bytes');
  assert.equal(createHash('sha256').update(bytes).digest('hex'),f.sha256,f.name+' sha256');
  assert.equal(createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex'),f.git_blob,f.name+' git blob');
}
const graph=new Function('input',await read('GRAPH.js'))(JSON.parse(await read('GRAPH_INPUTS.json')));
assert.equal(JSON.stringify(graph,null,2)+'\n',await read('GRAPH_REPORT.json'));
const built=new Function('input',await read('SOURCE_BUILDER.js'))(JSON.parse(await read('SOURCE_INPUTS.json')));
assert.equal(built.source,await read('GroupThreeUpperNineLocalCycle.lean.txt'));
assert.equal(built.audit,await read('GroupThreeUpperNineLocalCycle.audit.lean.txt'));
const inputs=JSON.parse(await read('CHECK_INPUTS.json'));
assert.equal(inputs.fullSource,await read('GroupThreeFullNineLocalCycle.lean.txt'));
assert.equal(inputs.fullAudit,await read('GroupThreeFullNineLocalCycle.audit.lean.txt'));
const review=new Function('input',await read('CHECK.js'))(inputs);
assert.equal(JSON.stringify(review,null,2)+'\n',await read('AUTHOR_REPORT.json'));
process.stdout.write(JSON.stringify({passed:review.passed,findings:review.findings.length,graph_states:graph.states.length,graph_complete:graph.complete,cycle_edges:graph.positive_cycle.cycle_edges.length,native:false})+'\n');
