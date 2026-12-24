'use strict';
// Fixed saved application only: no DFS or producer output is called.
const fs = require('fs'), path = require('path'), assert = require('assert');
const crypto = require('crypto');
const BASE = '/dev/shm/p196_494839_w20_mod11_control';
const CONTROL = '/dev/shm/p196_494839_prefix_window_control';
const OUT = __dirname;
const read = p => fs.readFileSync(p);
const json = p => JSON.parse(read(p));
const hash = b => crypto.createHash('sha256').update(b).digest('hex');
const compactHash = a => hash(Buffer.from(JSON.stringify(a)));
const gitBlob = b => crypto.createHash('sha1').update(Buffer.concat([
  Buffer.from('blob ' + b.length + '\0'), b])).digest('hex');
const report = json(path.join(CONTROL, 'results/receipt.json'));
const manifest = json(path.join(CONTROL, 'MANIFEST.json'));
const relation = json(path.join(CONTROL, 'results/relation.json'));
const remote = json(path.join(OUT, 'remote-source-pins.json'));
const phases = [45, 125, 205];
const frozen = '35434c6bac9717442ae5c30a4f0a1375dd28b376';
assert.strictEqual(report.sourceCommit, frozen);
assert.strictEqual(remote.commit, frozen);
assert.deepStrictEqual(relation.phases, phases);
assert.strictEqual(relation.necessaryWidth, 4);
assert.strictEqual(relation.originalCoefficientOrder, true);
const tracked = new Map();
function pin(p) {
  const b = read(p), h = hash(b);
  if (tracked.has(p)) assert.strictEqual(h, tracked.get(p));
  else tracked.set(p, h);
  return {bytes:b.length, sha256:h};
}
for (const f of manifest.files) {
  const p = path.join(CONTROL, f.path), actual = pin(p);
  assert.strictEqual(actual.bytes, f.bytes, p);
  assert.strictEqual(actual.sha256, f.sha256, p);
}
pin(path.join(CONTROL, 'MANIFEST.json'));
for (const p of report.pins) {
  const actual = pin(p.path);
  assert.strictEqual(actual.bytes, p.bytes, p.path);
  assert.strictEqual(actual.sha256, p.sha256, p.path);
}
for (const [name, expected] of Object.entries(report.inputs)) {
  const p = path.join(BASE, 'inputs', name), b = read(p), actual = pin(p);
  assert.strictEqual(actual.sha256, expected.sha256, name);
  assert.strictEqual(actual.bytes, expected.bytes, name);
  assert.strictEqual(gitBlob(b), expected.git_blob, name);
  if (remote.blobs[name]) assert.strictEqual(gitBlob(b), remote.blobs[name], name);
  assert.strictEqual(fs.statSync(p).mode & 0o777, 0o444, name);
}
const lean = read(relation.source.path).toString();
const definition = /^def triples45 : List \(List Nat\) := (.+)$/m.exec(lean);
assert(definition);
const tuples = JSON.parse(definition[1]);
assert.deepStrictEqual(tuples, relation.triples);
assert.strictEqual(tuples.length, 21);
assert.strictEqual(new Set(tuples.map(t => JSON.stringify(t))).size, 21);
assert(tuples.every(t => t.length === 3 && t.every(v => Number.isInteger(v) && v >= 0 && v <= 18)));
assert.strictEqual(hash(read(relation.source.path)), relation.source.sha256);

// Imports have require.main guards; no CLI or search runs here.
const frozenAudit = require(path.join(BASE, 'audit.js'));
const {P, state, saved, unchanged, boundaryAudit} = frozenAudit;
const {propagateJoined, packFrontier} = require(path.join(BASE, 'inputs/row-support.js'));
const beforeSaved = JSON.stringify(saved), beforeState = JSON.stringify(packFrontier(state));
assert.strictEqual(beforeState, beforeSaved);
assert.deepStrictEqual([saved.nodes, saved.failures, saved.frames.length, saved.frames.at(-1).next],
  [103, 71, 19, 5]);
assert.deepStrictEqual([P.T, P.K, P.domains.length, P.constraints.length], [240, 23, 28096, 16800]);
for (const t of phases) for (let j = 0; j < 3; j++) {
  assert.strictEqual(P.X[t][j], 23 * t + j);
  assert.strictEqual(P.names[P.X[t][j]], `x_${t}_${j}`);
}
const values = m => Array.from({length:19}, (_,i) => i).filter(i => (m >>> i) & 1);
function differences(a,b) {
  const out = [];
  for (let i = 0; i < a.length; i++) {
    assert.strictEqual(b[i] & a[i], b[i]);
    if (a[i] !== b[i]) out.push({variable:i, name:P.names[i], old:a[i], next:b[i],
      removed:values(a[i] & ~b[i])});
  }
  return out;
}
function statistics(d) {
  const out = {};
  for (let i=0; i<d.length; i++) {
    const group = P.names[i].split('_')[0].replace(/^const\d+$/, 'const');
    for (const key of ['all',group]) {
      const a = out[key] ||= {variables:0,values:0,singleton:0,nonsingleton:0,zero:0};
      const n = values(d[i]).length;
      a.variables++; a.values+=n; a.singleton+=n===1; a.nonsingleton+=n>1; a.zero+=n===0;
    }
  }
  return out;
}
function summarize(changes) {
  const out = {variables:changes.length, values:0, groups:{}, rows:{}};
  for (const c of changes) {
    const group = c.name.split('_')[0], n = c.removed.length;
    out.values += n; out.groups[group] = (out.groups[group] || 0) + n;
    if (group==='x') {
      const t = c.name.split('_')[1]; out.rows[t] = (out.rows[t] || 0) + n;
    }
  }
  return out;
}
const results = {};
for (const name of ['root','cursor']) {
  const caseDir = path.join(CONTROL,'results',name);
  const input = json(path.join(caseDir,'input-domains.json'));
  const baseline = json(path.join(BASE,'results',name,'baseline-domains.json'));
  const expectedInput = name==='root' ? saved.rootDomains : state.stack.at(-1).domains;
  assert.deepStrictEqual(input, baseline);
  assert.deepStrictEqual(input, expectedInput);
  assert.strictEqual(compactHash(input), report.cases[name].inputCompactHash);
  assert.deepStrictEqual(statistics(input), report.cases[name].input);
  const d = input.slice(), baselineResult = propagateJoined(P,d);
  assert.strictEqual(baselineResult.status, 'consistent');
  assert.deepStrictEqual(d,input);
  assert.deepStrictEqual(baselineResult, report.cases[name].baselineVerification);
  const rounds=[];
  for (let round=0; ;round++) {
    assert(round<4, 'fixed input unexpectedly requires extra rounds');
    const before=d.slice(), records=[];
    for (const t of phases) {
      const ids=P.X[t].slice(0,3), old=ids.map(i=>d[i]);
      const active=tuples.filter(tuple=>tuple.every((v,k)=>(old[k]>>>v)&1));
      assert(active.length>0, 'no contradiction is claimed');
      const support=[0,0,0];
      for (let k=0;k<3;k++) for (const tuple of active) support[k] |= 2**tuple[k];
      const next=old.map((mask,k)=>mask&support[k]);
      records.push({t,ids,names:ids.map(i=>P.names[i]),old,support,next,active});
      for (let k=0;k<3;k++) d[ids[k]]=next[k];
    }
    const direct=differences(before,d), directSummary=summarize(direct);
    assert.deepStrictEqual({records,changes:direct},json(path.join(caseDir,`round-${round}-table.json`)));
    assert.deepStrictEqual(directSummary,report.cases[name].rounds[round].direct);
    assert.strictEqual(report.cases[name].rounds[round].rejectedRow,null);
    if (direct.length===0) {
      assert.strictEqual(report.cases[name].rounds[round].status,'no_table_changes');
      rounds.push({round,direct:directSummary,physical:null});
      break;
    }
    const beforePhysical=d.slice(), physical=propagateJoined(P,d);
    assert.strictEqual(physical.status,'consistent');
    const induced=differences(beforePhysical,d), physicalSummary=summarize(induced);
    assert.deepStrictEqual(induced,json(path.join(caseDir,`round-${round}-physical-changes.json`)));
    assert.deepStrictEqual(physical,report.cases[name].rounds[round].physical.result);
    assert.deepStrictEqual(physicalSummary,report.cases[name].rounds[round].physical.changes);
    rounds.push({round,direct:directSummary,physical:physicalSummary});
  }
  const finalCheck=d.slice(), finalResult=propagateJoined(P,finalCheck);
  assert.strictEqual(finalResult.status,'consistent');
  assert.strictEqual(finalResult.changes,0);
  assert.deepStrictEqual(finalCheck,d);
  assert.deepStrictEqual(d,json(path.join(caseDir,'after-domains.json')));
  assert.deepStrictEqual(statistics(d),report.cases[name].after);
  assert.strictEqual(compactHash(d),report.cases[name].finalCompactHash);
  const all=differences(input,d), summary=summarize(all);
  assert.deepStrictEqual(all,json(path.join(caseDir,'all-domain-changes.json')));
  assert.deepStrictEqual(summary,report.cases[name].total);
  assert.deepStrictEqual([summary.variables,summary.values,summary.groups.x,summary.groups.u],[12,45,36,9]);
  assert.strictEqual(statistics(input).all.singleton,statistics(d).all.singleton);
  const boundary=boundaryAudit(d);
  assert.deepStrictEqual([boundary.scalarTails,boundary.oddPreTail,boundary.clockOneVLastFixed],[240,120,120]);
  results[name]={summary,rounds,inputCompactHash:compactHash(input),finalCompactHash:compactHash(d),
    allValuesBefore:statistics(input).all.values,allValuesAfter:statistics(d).all.values,
    noNewSingletons:true,finalPhysicalChanges:finalResult.changes,
    boundary:{scalarTails:boundary.scalarTails,oddPreTail:boundary.oddPreTail,clockOneVLastFixed:boundary.clockOneVLastFixed}};
  fs.writeFileSync(path.join(OUT,`${name}-recomputed-differences.json`),JSON.stringify(all,null,2)+'\n');
}
assert.deepStrictEqual(json(path.join(OUT,'root-recomputed-differences.json')),
  json(path.join(OUT,'cursor-recomputed-differences.json')));
assert.strictEqual(JSON.stringify(saved),beforeSaved);
assert.strictEqual(JSON.stringify(packFrontier(state)),beforeState);
unchanged();
for (const [p,digest] of tracked) assert.strictEqual(hash(read(p)),digest,p);
const cursor={nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,next:saved.frames.at(-1).next};
assert.deepStrictEqual(cursor,{nodes:103,failures:71,frames:19,next:5});
const receipt={
  status:'PASS_INDEPENDENT_FIXED_INPUT_APPLICATION_AUDIT',
  scope:'Only the saved21-triple restriction at45,125,205 and unchanged physical propagation on frozen354 root/cursor snapshots.',
  sourceCommit:frozen,remoteSourcePins:remote,
  checkedControlScript:pin(path.join(CONTROL,'control.js')),
  checkedLeanTupleSource:pin(relation.source.path),
  tupleCount:tuples.length,tupleOrder:tuples,
  coefficientBinding:'X[t][j]=23*t+j, original source order, independent rows45/125/205',
  actualWidth:23,necessaryTheoremWidth:4,cases:results,
  originalCursor:cursor,completeCursorSerializationUnchanged:true,
  trackedOriginalFileCount:tracked.size,allTrackedOriginalBytesUnchanged:true,
  noDFS:true,newBranchDecisions:0,noProducerMutation:true,
  noCapWitness:true,noLiveProducerCutClaim:true,noLeanVerificationClaim:true,
  auditScript:pin(__filename)
};
fs.writeFileSync(path.join(OUT,'audit-receipt.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify({status:receipt.status,tupleCount:receipt.tupleCount,cases:results,cursor,
  originalFilesUnchanged:receipt.trackedOriginalFileCount}));
