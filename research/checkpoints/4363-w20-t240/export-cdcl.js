#!/usr/bin/env node
'use strict';
const fs=require('fs'),crypto=require('crypto'),assert=require('node:assert/strict');
const base=require('./row-support.js'),paired=require('./paired-search.js');
const P=paired.build(),raw=fs.readFileSync(__dirname+'/paired-frontier.json'),saved=JSON.parse(raw);
assert.deepStrictEqual(base.packFrontier(paired.unpack(saved)),saved);
const rels=[{name:'norm',rows:P.constraints[0].table},{name:'sum',rows:P.constraints[2].table}];
for(let p=0;p<12;p++)rels.push({name:'w20_pair_'+p,rows:P.constraints[P.originalConstraints+p].table});
const cons=P.constraints.map((c,j)=>{
 const phase=j<P.originalConstraints?Math.floor(j/(3*P.K+1)):j-P.originalConstraints;
 const rid=c.label.startsWith('low_')||c.label.startsWith('high_')?0:c.label.startsWith('verified_pair_')?2+phase%12:1;
 assert.deepStrictEqual(rels[rid].rows,c.table);
 return[rid,c.vars,phase,c.label];
});
const blockers=[];
for(let i=0;i<saved.frames.length;i++){
 const f=saved.frames[i],limit=f.next-(i+1<saved.frames.length?1:0);
 assert(limit>=0);
 const prefix=saved.frames.slice(0,i).map(g=>[g.v,g.values[g.next-1]]);
 for(let j=0;j<limit;j++)blockers.push(prefix.concat([[f.v,f.values[j]]]));
}
assert.equal(blockers.length,34);
const model={status:'UNTRUSTED_CANDIDATE_PRODUCER_INPUT',dom:saved.rootDomains,rels,cons,names:P.names,X:P.X,blockers,
 metadata:{period:P.T,width:P.K,original_constraints:P.originalConstraints,total_constraints:P.constraints.length,
 frontier_nodes:saved.nodes,frontier_failures:saved.failures,frontier_frames:saved.frames.length,
 frontier_sha256:crypto.createHash('sha256').update(raw).digest('hex'),engine_git_blob:saved.engine_git_blob,pins:paired.pins,
 blocked_prefixes:blockers.length,scope:'Global migrated root domains plus exact completed-prefix blockers; never active-parent-only domains.'}};
const out=__dirname+'/cdcl-model.json';
fs.writeFileSync(out,JSON.stringify(model)+'\n');
console.log(JSON.stringify({bytes:fs.statSync(out).size,variables:model.dom.length,relations:rels.length,...model.metadata}));
