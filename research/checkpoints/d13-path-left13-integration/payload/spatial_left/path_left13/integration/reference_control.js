'use strict';
const fs=require('fs'),assert=require('assert/strict'),api=require('./path_reference.js');
const[mode,input,output,budget]=process.argv.slice(2);
const c=api.decodeState(fs.readFileSync(input,'utf8')),oldDecisions=c.stats.decisions;
let okay=null;
if(mode==='propagate_all'||mode==='propagate_undo'){
 assert.equal(Number(budget),0);const mark=c.trail.length;
 okay=api.propagate(c,c.cons.map((_,i)=>i),new Map());if(mode==='propagate_undo')api.undo(c,mark);
}else if(mode==='advance')api.advance(c,300000,Number(budget));
else throw Error('Unknown reference control mode');
fs.writeFileSync(output+'.tmp',api.encodeState(c));fs.renameSync(output+'.tmp',output);
console.log(JSON.stringify({mode,propagation_ok:okay,decision_delta:c.stats.decisions-oldDecisions,
 status:c.status,stats:c.stats,depth:c.stack.length,descend:c.descend,
 max_rss_kib:process.resourceUsage().maxRSS,no_production_adoption:true}));
