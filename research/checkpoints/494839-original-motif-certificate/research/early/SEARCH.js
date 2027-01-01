"use strict";
function assert(x,s){if(!x)throw Error(s);}
function step(d){const e=new Uint8Array(d.length+1);let c=0;for(let i=0;i<d.length;i++){const z=d[i]+d[d.length-1-i]+c;e[i]=z%10;c=(z/10)|0;}e[d.length]=c;return c?e:e.slice(0,d.length);}
function half(d){let s="";for(let i=0;i<(d.length>>1);i++)s+=String.fromCharCode(65+d[i]+d[d.length-1-i]);return s;}
function runMax(s){let m=0,n=0,a=-1,start=0,best=0,letter=null;for(let i=0;i<s.length;i++){const b=s.charCodeAt(i);if(a===b)n++;else{a=b;n=1;start=i;}if(n>m){m=n;best=start;letter=b-65;}}return{length:m,start:best,letter};}
function insertion(a,b){if(b.length<a.length)return null;let l=0,r=0;while(l<a.length&&a.charCodeAt(l)===b.charCodeAt(l))l++;while(r<a.length-l&&a.charCodeAt(a.length-r-1)===b.charCodeAt(b.length-r-1))r++;if(l+r!==a.length)return null;return{cut:l,added:b.length-a.length,inserted:Array.from(b.slice(l,l+b.length-a.length),c=>c.charCodeAt(0)-65)};}

async function search(config,resume,progress){
 const {maxN,maxP,bigIntSteps,checkpointEvery}=config,minN=resume.n;
 assert(Number.isSafeInteger(minN)&&minN>=0&&Number.isSafeInteger(maxN)&&maxN>=minN,"start bounds");
 assert(Number.isSafeInteger(maxP)&&maxP>0&&maxP<=1024,"period bounds");
 assert(/^[1-9][0-9]*$/.test(resume.digitsMSF),"canonical resumed digits");
 const ring=Array(maxP+1),matches=[],records=[],checkpoints=[],arithmeticRows=[];
 const counts={steps:0,bigIntChecks:0,pairs:0,centerMismatch:0,sameCenter:0,insertionFailure:0,insertionMatches:0,maxHalfRun:0};
 let d=Uint8Array.from(Array.from(resume.digitsMSF).reverse(),x=>Number(x)),big=BigInt(resume.digitsMSF);
 assert(d.length===resume.fullPairRow.length,"resumed row width");
 for(let i=0;i<d.length;i++)assert(d[i]+d[d.length-1-i]===resume.fullPairRow[i],"resumed folded row "+i);
 for(let t=minN;t<=maxN+maxP;t++){
  arithmeticRows.push({n:t,digitsMSF:Array.from(d).reverse().join("")});
  const w=half(d),center=d.length%2?2*d[d.length>>1]:null,m=runMax(w),state={n:t,w,center,width:d.length};
  if(m.length>counts.maxHalfRun){counts.maxHalfRun=m.length;records.push({n:t,width:d.length,center,...m});}
  if(t-minN<=bigIntSteps){assert(Array.from(d).reverse().join("")===String(big),"independent BigInt "+t);counts.bigIntChecks++;if(t-minN<bigIntSteps)big+=BigInt(String(big).split("").reverse().join(""));}
  for(let p=Math.max(1,t-maxN);p<=Math.min(maxP,t-minN);p++){
   const n=t-p,a=ring[n%(maxP+1)];assert(a&&a.n===n,"ring "+n);counts.pairs++;
   if(a.center!==center){counts.centerMismatch++;continue;}counts.sameCenter++;
   const hit=insertion(a.w,w);if(hit===null){counts.insertionFailure++;continue;}
   counts.insertionMatches++;matches.push({n,p,widthStart:a.width,widthEnd:d.length,center,...hit,sourceHalf:Array.from(a.w,c=>c.charCodeAt(0)-65),targetHalf:Array.from(w,c=>c.charCodeAt(0)-65)});
  }
  ring[t%(maxP+1)]=state;
  if((t-minN)%checkpointEvery===0||t===maxN+maxP){const cp={n:t,width:d.length,maxHalfRun:m.length,observedMax:counts.maxHalfRun,pairs:counts.pairs,firstDigits:Array.from(d.slice(-32)).reverse().join(""),lastDigits:Array.from(d.slice(0,32)).reverse().join("")};checkpoints.push(cp);if(progress)await progress(cp);}
  if(t<maxN+maxP){d=step(d);counts.steps++;}
 }

 assert(counts.pairs===(maxN-minN+1)*maxP,"complete finite grid");
 assert(counts.centerMismatch+counts.sameCenter===counts.pairs&&counts.insertionFailure+counts.insertionMatches===counts.sameCenter,"exact partition");
 return{schema:"P196_LITERAL196_MOTIF_SINGLE_INSERTION_SEARCH_V1",status:"COMPLETE_DECLARED_FINITE_GRID",proof_status:"CLOUD_ARITHMETIC_NOT_LEAN_KERNEL_EVALUATION",config,resumed_from:resume.source,minN,counts,matches,records,checkpoints,arithmeticRows,
 terminal:{n:maxN+maxP,digitsMSF:Array.from(d).reverse().join("")},
 scope:"Necessary same-center single-contiguous-insertion test for a returning finite Frame.word with nonnegative accumulated motif exponent. Only the declared finite grid is exhausted. No global run bound or absence of all certificates is claimed.",
 arithmetic:"Original positive decimal reverse-and-add with least-significant-first digits; true folded center and reflected sums. Starts at the exact canonical seed 196 and checks independent BigInt equality at every reconstructed row. Prefix reconstruction supports this newly requested insertion predicate and is not itself a new theorem. The tested insertion relation is distinct from run-label equality."};
}
