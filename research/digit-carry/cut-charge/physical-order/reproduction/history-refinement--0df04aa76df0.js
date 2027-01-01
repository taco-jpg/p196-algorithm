// One-generation ordered-charge history overlay. No new carry engine.
// Source and parent overlay are pinned. Not a Lean proof.
// Usage: node history-refinement.js [rounds=120] [MOD=99] [P=2] [k=3]
"use strict";
function history(s){
function rep(a,b){if(!s.includes(a))throw Error("missing "+a);s=s.replaceAll(a,b)}
rep("const LM=new Map(),LD=[],","const LM=new Map(),LD=[],TM=new Map(),TD=[],");
rep("tc=(c,r)=>char(1000000+K*(c===null?0:1+c/2)+r),tdecode=a=>{let x=Math.floor((a-1000000)/K);return x===0?null:2*(x-1)}","tc=(c,r,pr)=>{let key=[c,r,pr].join(','),i=TM.get(key);if(i===undefined){i=TD.length;TM.set(key,i);TD.push([c,r,pr])}return char(1000000+i)},tdecode=a=>TD[a-1000000][0]");
rep("lab=(g,s,q,b,r)=>{let a=[g,s,q,b,r]","lab=(g,s,q,b,r,pr)=>{let a=[g,s,q,b,r,pr]");
rep("function labels(Q,c,g){","function labels(Q,c,g,prevQ){let cuts=[0];for(let q of prevQ)cuts.push(adv(cuts.at(-1),q));if(Q.length>cuts.length)throw Error('history width');");
rep("lab(g,s,Q[i],h[i+1],r)","lab(g,s,Q[i],h[i+1],r,cuts[i])");
rep("let L=new Map,pad='??'.repeat(k-1),n=0;","let L=new Map,pad='??'.repeat(k-1),n=0,prevQ=[];");
rep("labels(Q,c,g).join(''),tt=tc(c,Q.reduce(adv,0))","labels(Q,c,g,prevQ).join(''),tt=tc(c,Q.reduce(adv,0),prevQ.reduce(adv,0))");
rep("}N=NN}return{L,n}","}prevQ=Q;N=NN}return{L,n}");
rep("lab(g1,u,tr[1],h,r1)","lab(g1,u,tr[1],h,r1,r)");
rep("(a-1000000)%K===r","TD[a-1000000][1]===r");
rep("tc(c1,r1)","tc(c1,r1,r)");
rep("lab(g1,u,x,h,r1),tc(c1,adv(r1,x))","lab(g1,u,x,h,r1,r),tc(c1,adv(r1,x),r)");
return s;
}
function audit(F,k){const {L}=F.run(196n,300,k,20);let N=196n,prevQ=[],passed=0;function step(n){return n+BigInt(String(n).split('').reverse().join(''))}for(let t=0;t<300;t++){let {Q,c}=F.fold(N),NN=step(N),NNN=step(NN),g=+(String(NN).length>String(N).length),g1=+(String(NNN).length>String(NN).length);if(String(N)===String(N).split('').reverse().join(''))throw Error("literal palindrome "+t);if(Q.length>=20){let A=F.labels(Q,c,g,prevQ),cat=A.slice(0,2).join('')+F.tc(c,Q.reduce(F.adv,0),prevQ.reduce(F.adv,0));let {Q:Q1,c:c1}=F.fold(NN),B=F.labels(Q1,c1,g1,Q),G=F.graph(L.get(cat),k,20,cat,g1,200000);let v=0;for(let i=0;i<Q.length;i++){let hit=G.E[v].find(([j,y,q])=>q===Q[i]&&y===F.back(B[i])&&G.nodes[j][0].endsWith(A[i]));if(!hit)throw Error("literal edge "+t+" "+i);v=hit[0]}let x=Q1.length>Q.length?F.back(B.at(-1)):null,term=F.tc(c1,Q1.reduce(F.adv,0),Q.reduce(F.adv,0));if(!G.T[v].some(([a,b,d])=>a===F.back(F.tc(c,Q.reduce(F.adv,0),prevQ.reduce(F.adv,0)))&&b===x&&d===term))throw Error("literal terminal "+t);passed++}prevQ=Q;N=NN}return passed}
const cp=require("node:child_process");
const sha="1b1229be6fcc107e6f6bda2488fc42c46c7221f1";
const src=cp.execFileSync("git",["cat-file","blob",sha],{encoding:"utf8"});
const parent=cp.execFileSync("git",["show","ffc2b072ba4adcad8dc7f27aa5052c3e94135d65:research/checkpoints/ordered-cut-charge/ordered-tag-overlay.js"],{encoding:"utf8"});
const {overlay}=new Function(parent.split('const fs=require("node:fs")')[0]+";return {overlay};")();
const rounds=Number(process.argv[2]||120),MOD=Number(process.argv[3]||99),P=Number(process.argv[4]||2),k=Number(process.argv[5]||3);
const F=new Function(history(overlay(src,MOD,P))+";return portSFT();")();
console.log(JSON.stringify({rounds,MOD,P,k,audited:audit(F,k)}));
const v=F.solve(196n,300,k,20,rounds,200000);
console.log(JSON.stringify(Object.fromEntries(Object.entries(v).filter(([k])=>k!=="L"))));
