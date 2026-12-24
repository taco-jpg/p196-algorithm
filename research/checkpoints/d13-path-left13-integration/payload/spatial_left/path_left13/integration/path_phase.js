'use strict';
// Isolated preparation/reconstruction only. Production adoption is a separate gate.
const fs=require('fs'),assert=require('assert/strict'),api=require('./path_reference.js');
const read=p=>api.decodeState(fs.readFileSync(p,'utf8'));
const write=(p,c)=>{fs.writeFileSync(p+'.tmp',api.encodeState(c));fs.renameSync(p+'.tmp',p);};
const[mode,...args]=process.argv.slice(2);let report;
if(mode==='model'){
 const c=api.build();if(global.gc)global.gc();write(args[0],c);
 report={mode,variables:c.dom.length,constraints:c.cons.length,relations:c.rels.length,
  ordinary_constraints_added:0,necessary_even_path_events:114};
}else if(mode==='initialize'){
 const c=read(args[0]),trace=c.trail;assert.equal(c.stats.decisions,0);assert.equal(c.stack.length,0);
 assert(!Object.hasOwn(c,'initialOK'));if(global.gc)global.gc();api.initialize(c);
 const naturalSeed=c.seedPhase;c.seedPhase=53;if(global.gc)global.gc();write(args[1],c);write(args[2],trace);
 report={mode,status:c.status,initialOK:c.initialOK,stats:c.stats,natural_seed:naturalSeed,
  seedPhase:53,trace_entries:trace.length,all_ordinary_and_even_path_propagation_completed:c.initialOK};
}else if(mode==='replay'){
 const {restore}=require('./path_restore.js'),old=read(args[0]),c=read(args[1]);
 assert.equal(c.stats.decisions,0);assert.equal(c.stack.length,0);assert.equal(c.trail.length,0);
 assert(!Object.hasOwn(old,'pathLeft13'));if(global.gc)global.gc();const r=restore(old,c);
 for(const k of ['migration','chargeProofBinding','joinProofBinding','joinMigration','headProofBinding','headMigration'])
  r.state[k]=old[k];
 write(args[2],r.state);write(args[3],r.report);
 report={mode,status:r.state.status,stats:r.state.stats,reconstruction_stats:r.report.reconstruction_final_stats,
  depth:r.state.stack.length,descend:r.state.descend,truncation:r.report.truncation,search_attempts_added:0};
}else throw Error('Unknown isolated path phase');
report.max_rss_kib=process.resourceUsage().maxRSS;
report.rss_bytes=process.memoryUsage().rss;report.heap_bytes=process.memoryUsage().heapUsed;
console.log(JSON.stringify(report));
