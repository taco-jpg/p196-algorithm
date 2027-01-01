// Ordered cut-charge refinement of native #965, not a new transition engine.
// Source blob: 1b1229be6fcc107e6f6bda2488fc42c46c7221f1
// Usage: node ordered-tag-overlay.js [source-file-or--] [mod=99] [cut-period=2] [k=3] [rounds=45]
// '-' obtains pinned source with git cat-file. All results exploratory, no Lean claim.
// The source transition and terminal functions are unmodified. Tags encode
// (Horner residue mod MOD, halfwidth index mod P). The odd-centre filter follows
// from original n divisible by 11 after its first even-width input. The tag
// update at the odd G newborn folded column is essential. Audit all 216 literal
// eligible source paths and their exact output labels/terminals before saturation.
// A cap or any Bad path is NOT a proof. A candidate fixed point still needs
// independent soundness and original Lean kernel verification.
"use strict";
function overlay(src,MOD,P){
let s=src.split("const F=portSFT();")[0],K=MOD*P;
if(!Number.isSafeInteger(MOD)||MOD<=0||MOD%99||!Number.isSafeInteger(P)||P<=0)throw Error("Require MOD positive multiple of 99 and P positive");
function rep(a,b){if(!s.includes(a))throw Error("missing "+a);s=s.replaceAll(a,b)}
const start=s.indexOf("lab=(g,s,q,b,r)"),end=s.indexOf(",category=",start);if(start<0||end<0)throw Error("source layout");s=s.slice(0,start)+`lab=(g,s,q,b,r)=>{let a=[g,s,q,b,r],key=a.join(','),v=LM.get(key);if(v===undefined){v=LD.length;if(v>=1000000)throw Error('label capacity '+v);LM.set(key,v);LD.push(a)}return v},dec=a=>LD[a]`+s.slice(end);
rep("function portSFT(){",`function portSFT(){const LM=new Map(),LD=[],MOD=${MOD},P=${P},K=${K},adv=(r,q)=>(10*(r%MOD)+q)%MOD+MOD*((Math.floor(r/MOD)+1)%P);`);
rep("40000+9*","40000+K*");rep("(a-40000)/9","(a-40000)/K");rep("(a-40000)%9","(a-40000)%K");rep("(r+Q[i])%9","adv(r,Q[i])");rep("Q.reduce((x,y)=>x+y,0)%9","Q.reduce(adv,0)");rep("(r+q)%9","adv(r,q)");rep("(r1+tr[1])%9","adv(r1,tr[1])");rep("(r1+x)%9","adv(r1,x)");
rep("if((a-40000)%K===r&&term(g,s,c))","if((a-40000)%K===r&&(c===null||(r%MOD)%11===c/2%11)&&term(g,s,c))");
rep("for(let j=0;j<99;j++)if(mask>>BigInt(j)&1n){","while(mask){let bit=mask&-mask,j=bit.toString(2).length-1;mask^=bit;");
rep("40000","1000000");rep("char=x=>String.fromCharCode(1024+x),back=c=>c.charCodeAt(0)-1024","char=x=>String.fromCharCode(1024+Math.floor(x/60000),1024+x%60000),back=c=>(c.charCodeAt(0)-1024)*60000+c.charCodeAt(1)-1024");rep("'?'.repeat(k-1)","'??'.repeat(k-1)");rep("B.slice(0,2)","B.slice(0,4)");rep("i+k<=v.length;i++","i+2*k<=v.length;i+=2");rep("v.slice(i,i+k)","v.slice(i,i+2*k)");rep("back(cat[0])","back(cat.slice(0,2))");rep("a.slice(0,-1)","a.slice(0,-2)");rep("back(a.at(-1))","back(a.slice(-2))");rep("slice(-k+1)","slice(-2*(k-1))");rep("cat.length<2","cat.length<4");rep("c.length===2","c.length===4");rep("cat.length===1","cat.length===2");rep("[...c].map(back)","c.match(/.{2}/gs).map(back)");
let b0=s.indexOf("function bad(G)"),b1=s.indexOf("function images(",b0);s=s.slice(0,b0)+`function bad(G){if(!G.live[0])return null;for(let mode=0;mode<2;mode++){let V=[0],parent=new Map([[0,null]]);for(let j=0;j<V.length;j++){let i=V[j],hit=G.T[i].find(([a])=>tdecode(a)===null||(mode===0?tdecode(a)<=9:tdecode(a)===0));if(hit){let Q=[],v=i;while(parent.get(v)!==null){let [u,q]=parent.get(v);Q.push(q);v=u}Q.reverse();let c=tdecode(hit[0]),N=BigInt(Q.map(q=>Math.min(9,q)).join('')+(c===null?'':String(c/2))+Q.slice().reverse().map(q=>Math.max(0,q-9)).join('')),step=N+BigInt(String(N).split('').reverse().join(''));if(String(step)!==String(step).split('').reverse().join(''))throw Error('bad witness not palindrome');return {mode,Q,c,N:String(N),step:String(step)}}for(let [v,y,q]of G.E[i])if(G.live[v]&&!parent.has(v)&&(mode===0?q<=9:i===0?q===11:q===0||q===11)){parent.set(v,[i,q]);V.push(v)}}}return null}\n`+s.slice(b1);
rep("if(bad(G))return{bad:true,r,c:","let witness=bad(G);if(witness)return{bad:true,witness,r,c:");
rep("return{solve,run,graph,images,bad}","return{solve,run,graph,images,bad,fold,labels,tc,back,dec,adv}");
return s;
}
function audit(F,k){const {L}=F.run(196n,300,k,20);let N=196n,passed=0;function step(n){return n+BigInt(String(n).split('').reverse().join(''))}for(let t=0;t<300;t++){let {Q,c}=F.fold(N),NN=step(N),NNN=step(NN),g=+(String(NN).length>String(N).length),g1=+(String(NNN).length>String(NN).length);if(String(N)===String(N).split('').reverse().join(''))throw Error("literal palindrome "+t);if(Q.length>=20){let A=F.labels(Q,c,g),cat=A.slice(0,2).join('')+F.tc(c,Q.reduce(F.adv,0));let {Q:Q1,c:c1}=F.fold(NN),B=F.labels(Q1,c1,g1),G=F.graph(L.get(cat),k,20,cat,g1,200000);let v=0;for(let i=0;i<Q.length;i++){let hit=G.E[v].find(([j,y,q])=>q===Q[i]&&y===F.back(B[i])&&G.nodes[j][0].endsWith(A[i]));if(!hit)throw Error("literal edge "+t+" "+i);v=hit[0]}let x=Q1.length>Q.length?F.back(B.at(-1)):null,term=F.tc(c1,Q1.reduce(F.adv,0));if(!G.T[v].some(([a,b,d])=>a===F.back(F.tc(c,Q.reduce(F.adv,0)))&&b===x&&d===term))throw Error("literal terminal "+t);passed++}N=NN}return passed}
const fs=require("node:fs"),cp=require("node:child_process"),crypto=require("node:crypto");
const sha="1b1229be6fcc107e6f6bda2488fc42c46c7221f1";
const src=process.argv[2]&&process.argv[2]!=="-"?fs.readFileSync(process.argv[2]):cp.execFileSync("git",["cat-file","blob",sha]);
const hash=crypto.createHash("sha1").update("blob "+src.length+"\0").update(src).digest("hex");
if(hash!==sha)throw Error("source SHA mismatch: "+hash);
const MOD=Number(process.argv[3]||99),P=Number(process.argv[4]||2),k=Number(process.argv[5]||3),rounds=Number(process.argv[6]||45);
const F=new Function(overlay(src.toString("utf8"),MOD,P)+";return portSFT();")();
console.log(JSON.stringify({MOD,P,k,rounds,audited:audit(F,k)}));
const v=F.solve(196n,300,k,20,rounds,200000);
console.log(JSON.stringify(Object.fromEntries(Object.entries(v).filter(([k])=>k!=="L"))));
