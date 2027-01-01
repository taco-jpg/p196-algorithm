// Exact predecessor-port and projected-language intersection overlay.
// Native corrected source and ordered overlay pinned; no new carry engine.
// Usage: node predecessor-intersection.js [rounds=120] [MOD=99] [P=2] [k=3]
// At a possible fixed point L, each accepted row has a physically checked
// predecessor in the base-factor projection of L union initial short rows.
// The successor remembers the actual current row; this gives its predecessor
// membership automatically. No all-time safe fixed point is known.
// k>=3 retains the previous final port at an odd-growth newborn column.
// This is an exploratory exact abstraction, NOT a Lean proof.
"use strict";
function parent(s){
function rep(a,b){if(!s.includes(a))throw Error("missing "+a);s=s.replaceAll(a,b)}
rep("const LM=new Map(),LD=[],","const LM=new Map(),LD=[],TM=new Map(),TD=[],");
rep("tc=(c,r)=>char(1000000+K*(c===null?0:1+c/2)+r),tdecode=a=>{let x=Math.floor((a-1000000)/K);return x===0?null:2*(x-1)}","tc=(c,r,pr=null)=>{let key=JSON.stringify([c,r,pr]),i=TM.get(key);if(i===undefined){i=TD.length;TM.set(key,i);TD.push([c,r,pr])}return char(1000000+i)},tdecode=a=>TD[a-1000000][0]");
rep("lab=(g,s,q,b,r)=>{let a=[g,s,q,b,r]","lab=(g,s,q,b,r,pr=null)=>{let a=[g,s,q,b,r,pr]");
rep("function labels(Q,c,g){","function labels(Q,c,g,prev=null){if(prev&&Q.length>prev.B.length+1)throw Error('history width');");
rep("lab(g,s,Q[i],h[i+1],r)","lab(g,s,Q[i],h[i+1],r,prev?(i<prev.B.length?prev.B[i]:prev.T):null)");
const r0=s.indexOf("function run("),r1=s.indexOf("function graph(",r0);s=s.slice(0,r0)+`function addRow(L,B,T,k){if(B.length<2)return;let key=B.slice(0,2).join('')+T,S=L.get(key)||new Set;L.set(key,S);let v='??'.repeat(k-1)+B.join('')+T;for(let i=0;i+2*k<=v.length;i+=2)S.add(v.slice(i,i+2*k))}
function run(N,T,k,min){let L=new Map,B0=new Map,n=0,prev=null;for(let t=0;t<T;t++){let {Q,c}=fold(N),NN=N+BigInt(N.toString().split('').reverse().join('')),g=+(NN.toString().length>N.toString().length),r=Q.reduce(adv,0),B=labels(Q,c,g),tt=tc(c,r);if(Q.length>=min){n++;if(!prev)throw Error('missing prev');addRow(L,labels(Q,c,g,prev),tc(c,r,prev.T),k)}else addRow(B0,B,tt,k);prev={B:B.map(back),T:back(tt)};N=NN}return{L,B0,n}}
function strip(x){if(x==='??')return x;let a=back(x);return a<1000000?char(lab(...dec(a).slice(0,5))):tc(...TD[a-1000000].slice(0,2))}
function chunks(s){let a=[];for(let i=0;i<s.length;i+=2)a.push(s.slice(i,i+2));return a}
function projection(L,B0){let R=new Map([...B0].map(([c,S])=>[c,new Set(S)]));for(let[c,S]of L){let cat=chunks(c).map(strip).join(''),D=R.get(cat)||new Set;R.set(cat,D);for(let a of S)D.add(chunks(a).map(strip).join(''))}return R}
function hist(a){return a<1000000?dec(a)[5]:TD[a-1000000][2]}
function prevCols(p){return chunks(p).map(x=>x==='??'?null:hist(back(x)))}
function priorStep(a){let [g,s,q,b,r]=dec(a),tr=next(g,s,q,b);if(!tr)return null;return {g,s:tr[0],r:adv(r,q),out:tr[1]}}
function priorEnd(last,T){if(last===null||last>=1000000||T<1000000)return null;let tr=priorStep(last),[c,r]=TD[T-1000000];if(!tr||tr.r!==r||!term(tr.g,tr.s,c)||(c!==null&&(r%MOD)%11!==c/2%11))return null;return end(tr.g,tr.s,c)}
function prevWord(p){return p.map(x=>x===null?'??':char(x)).join('')}
function priorCol(p,a,q,PS,PT){let prev=prevCols(p),h=hist(a),last=prev.at(-1);if(h===null||h===undefined||last>=1000000)return false;if(!PS.has(prevWord(prev)+char(h)))return false;if(h>=1000000){if(h!==PT)return false;let e=priorEnd(last,h);return !!e&&e[0]===q}let [g,s,qq,b,r]=dec(h),tr=priorStep(h);if(!tr||tr.out!==q)return false;if(last===null)return s===(g?40:4)&&r===0;let a0=priorStep(last);return !!a0&&a0.g===g&&a0.s===s&&a0.r===r}
function priorTerm(p,a,c,PS,PT){if(hist(a)!==PT)return false;let prev=prevCols(p),last=prev.at(-1);if(last===PT){let e=priorEnd(prev.at(-2),PT);return !!e&&e[0]!==null&&e[1]===c}if(last===null||last>=1000000||!PS.has(prevWord(prev)+char(PT)))return false;let e=priorEnd(last,PT);return !!e&&e[0]===null&&e[1]===c}
`+s.slice(r1);
rep("function graph(S,k,min,cat,g1,cap){","function graph(S,k,min,cat,g1,cap,prj){if(k<3)throw Error('need k>=3');let PT=hist(back(cat.slice(4,6))),PC=char(hist(back(cat.slice(0,2))))+char(hist(back(cat.slice(2,4))))+char(PT),PS=prj.get(PC)||new Set;");
rep("if(gg!==g||ss!==s||rr!==r||!n&&q!==phase)continue;","if(gg!==g||ss!==s||rr!==r||!n&&q!==phase||!priorCol(p,a,q,PS,PT))continue;");
rep("lab(g1,u,tr[1],h,r1)","lab(g1,u,tr[1],h,r1,lab(gg,ss,q,b,rr))");
rep("(a-1000000)%K===r","TD[a-1000000][1]===r");
rep("&&term(g,s,c)){let [x,c1]","&&term(g,s,c)&&priorTerm(p,a,c,PS,PT)){let [x,c1]");
rep("tc(c1,r1)","tc(c1,r1,back(tc(c,r)))");
rep("lab(g1,u,x,h,r1),tc(c1,adv(r1,x))","lab(g1,u,x,h,r1,back(tc(c,r))),tc(c1,adv(r1,x),back(tc(c,r)))");
rep("let{L,n}=run(N,T,k,min),logs=[];","let{L,B0,n}=run(N,T,k,min),logs=[];");
rep("let A=new Map([...L].map","let prj=projection(L,B0),A=new Map([...L].map");
rep("graph(S,k,min,c,g,cap)","graph(S,k,min,c,g,cap,prj)");
rep("return{solve,run,graph,images,bad,fold,labels,tc,back,dec,adv}","return{solve,run,graph,images,bad,fold,labels,tc,back,dec,adv,projection}");
return s;
}
function audit(F,k){const {L,B0}=F.run(196n,300,k,20),prj=F.projection(L,B0);let N=196n,prev=null,passed=0;function step(n){return n+BigInt(String(n).split('').reverse().join(''))}for(let t=0;t<300;t++){let {Q,c}=F.fold(N),NN=step(N),NNN=step(NN),g=+(String(NN).length>String(N).length),g1=+(String(NNN).length>String(NN).length),cur={B:F.labels(Q,c,g).map(F.back),T:F.back(F.tc(c,Q.reduce(F.adv,0)))};if(String(N)===String(N).split('').reverse().join(''))throw Error("literal palindrome "+t);if(Q.length>=20){let A=F.labels(Q,c,g,prev),cat=A.slice(0,2).join('')+F.tc(c,Q.reduce(F.adv,0),prev.T);let {Q:Q1,c:c1}=F.fold(NN),B=F.labels(Q1,c1,g1,cur),G=F.graph(L.get(cat),k,20,cat,g1,200000,prj);let v=0;for(let i=0;i<Q.length;i++){let hit=G.E[v].find(([j,y,q])=>q===Q[i]&&y===F.back(B[i])&&G.nodes[j][0].endsWith(A[i]));if(!hit)throw Error("literal edge "+t+" "+i);v=hit[0]}let x=Q1.length>Q.length?F.back(B.at(-1)):null,term=F.tc(c1,Q1.reduce(F.adv,0),cur.T);if(!G.T[v].some(([a,b,d])=>a===F.back(F.tc(c,Q.reduce(F.adv,0),prev.T))&&b===x&&d===term))throw Error("literal terminal "+t);passed++}prev=cur;N=NN}return passed}
const cp=require("node:child_process");
const sha="1b1229be6fcc107e6f6bda2488fc42c46c7221f1";
const src=cp.execFileSync("git",["cat-file","blob",sha],{encoding:"utf8"});
const base=cp.execFileSync("git",["show","ffc2b072ba4adcad8dc7f27aa5052c3e94135d65:research/checkpoints/ordered-cut-charge/ordered-tag-overlay.js"],{encoding:"utf8"});
const {overlay}=new Function(base.split('const fs=require("node:fs")')[0]+";return {overlay};")();
const rounds=Number(process.argv[2]||120),MOD=Number(process.argv[3]||99),P=Number(process.argv[4]||2),k=Number(process.argv[5]||3);
const F=new Function(parent(overlay(src,MOD,P))+";return portSFT();")();
console.log(JSON.stringify({rounds,MOD,P,k,audited:audit(F,k)}));
const v=F.solve(196n,300,k,20,rounds,200000);
console.log(JSON.stringify(Object.fromEntries(Object.entries(v).filter(([k])=>k!=="L"))));
