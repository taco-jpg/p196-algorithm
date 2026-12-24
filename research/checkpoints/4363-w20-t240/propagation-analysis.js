#!/usr/bin/env node
// Functional propagation diagnostic only; no DFS or solver and no theorem claim.
const fs=require('fs'),path=require('path');
const {capCSP,propagate}=require('./csp.js');
const fixture=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'),'utf8'));
const P=capCSP(23,fixture),d=P.domains.slice();
const count=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
const before=propagate(P,d,null,250000);
const tailBefore=P.X.map(row=>d[row[22]]);
const oddCarryBefore=P.C.filter((row,t)=>t%2).map(row=>d[row[22]]);
let newlyTightened=0;
for(let t=0;t<240;t++){
 const x=P.X[t][22],b=1<<P.right.rows[t][0];
 if(d[x]!==b)newlyTightened++;d[x]&=b;
 if(t%2){const c=P.C[t][22],v=1<<P.right.low[t][0];if(d[c]!==v)newlyTightened++;d[c]&=v;}
}
const after=propagate(P,d,null,250000);
const summary={kind:'Exact-table propagation only; no search or theorem',width:23,before,after,newlyTightened,
 tailInitiallySingleton:tailBefore.filter(x=>count(x)===1).length,
 oddCarryInitiallySingleton:oddCarryBefore.filter(x=>count(x)===1).length,
 totalVariables:P.domains.length,remainingFree:d.filter(x=>count(x)>1).length};
fs.writeFileSync(path.join(__dirname,'propagation-analysis.json'),JSON.stringify({summary,tailBefore,oddCarryBefore,domains:d})+'\n');
console.log(JSON.stringify(summary));
