"use strict";
// Literal196 finite supplied-profile search. Arithmetic evidence only.
// Digits are least-significant first; marked run null = Lean Option.none.
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function assert(ok,msg){if(!ok)throw new Error(msg);}
function digitStep(d){const out=[];let c=0;for(let i=0;i<d.length;i++){const z=d[i]+d[d.length-1-i]+c;out.push(z%10);c=Math.floor(z/10);}if(c!==0)out.push(c);return out;}
function pairRow(d){return d.map((x,i)=>x+d[d.length-1-i]);}
function foldedStep(q){const d=[];let c=0;for(const a of q){const z=a+c;d.push(z%10);c=Math.floor(z/10);}if(c!==0)d.push(c);return pairRow(d);}
function maximalRuns(q){const rs=[];for(let i=0;i<Math.floor(q.length/2);i++){const a=q[i],last=rs[rs.length-1];if(last&&last[0]===a)last[1]++;else rs.push([a,1]);}return rs;}
function trueCenter(q){return q.length%2===0?null:q[Math.floor(q.length/2)];}
function palindromeDigits(d){for(let i=0,j=d.length-1;i<j;i++,j--)if(d[i]!==d[j])return false;return true;}
function badRow(q){return q.every(a=>a<=9)||(q[0]===11&&q.every(a=>a===0||a===11));}
function admissible(q){return q.length>0&&q[0]>0&&q.every((a,i)=>Number.isSafeInteger(a)&&0<=a&&a<=18&&a===q[q.length-1-i])&&(q.length%2===0||q[Math.floor(q.length/2)]%2===0);}
function blockCarry(a,e){return Math.floor((a+e)/10);}
function blockDigit(a,e){return (a+blockCarry(a,e))%10;}
function labelExit(as,e){for(const a of as)e=blockCarry(a,e);return e;}
function blockFragments(a,n,l,b,delay,growth){
 if(n===0)return [];
 if(growth===0){if(n===1)return [[(a+l)%10+(a+b)%10,1]];
 return [[(a+l)%10+blockDigit(a,b),1],[blockDigit(a,l)+blockDigit(a,b),n-2],[blockDigit(a,l)+(a+b)%10,1]];}
 return [[(a+l)%10+delay,1],[blockDigit(a,l)+blockDigit(a,b),n-1]];
}
function profileBlock(a,o,l,b,delay,growth){
 if(o!==null)return blockFragments(a,o,l,b,delay,growth);
 if(growth===0)return [[(a+l)%10+blockDigit(a,b),1],[blockDigit(a,l)+blockDigit(a,b),null],[blockDigit(a,l)+(a+b)%10,1]];
 return [[(a+l)%10+delay,1],[blockDigit(a,l)+blockDigit(a,b),null]];
}
function normalizeProfile(fs){
 // Source right fold; rev's final entry represents the normalized tail's head.
 const rev=[];for(let i=fs.length-1;i>=0;i--){const [a,o]=fs[i];if(o===0)continue;
 const first=rev[rev.length-1];if(first&&first[0]===a)first[1]=(o===null||first[1]===null)?null:o+first[1];else rev.push([a,o]);}
 return rev.reverse();
}
function profileSuccessor(c){
 const ps=c.runs,labels=ps.map(x=>x[0]),center=c.center;
 const low=labelExit(labels,0),h=center===null?low:blockCarry(center,low);
 const g=labelExit(labels.slice().reverse(),h);
 const delayFinal=labels.length===0?g:(labels[labels.length-1]+h)%10;
 const suffix=Array(ps.length);let b=h;
 for(let i=ps.length-1;i>=0;i--){suffix[i]=b;b=blockCarry(ps[i][0],b);}
 const fs=[];let l=0,delay=g;
 for(let i=0;i<ps.length;i++){const [a,o]=ps[i],bAt=suffix[i];for(const r of profileBlock(a,o,l,bAt,delay,g))fs.push(r);l=blockCarry(a,l);delay=(a+bAt)%10;}
 if(g!==0&&center!==null)fs.push([(center+low)%10+delayFinal,1]);
 const nextCenter=g===0?(center===null?null:2*((center+low)%10)):(center===null?2*delayFinal:null);
 return {runs:normalizeProfile(fs),center:nextCenter};
}
function fits(c,s,K){return c.center===s.center&&c.runs.length===s.runs.length&&c.runs.every((r,i)=>r[0]===s.runs[i][0]&&(r[1]===null?K<=s.runs[i][1]:r[1]===s.runs[i][1]));}
function controlKey(s){return s.runs.map(x=>x[0]).join(",")+"|"+(s.center===null?"none":s.center);}
async function searchLiteral196(config,onProgress){
 const {maxN,maxP,maxOptional,maxCandidates,bigIntThrough,checkpointEvery}=config;
 assert(Number.isSafeInteger(maxN)&&maxN>=12&&Number.isSafeInteger(maxP)&&maxP>0,"bounds");
 assert(maxOptional>=0&&maxOptional<=30&&Number.isSafeInteger(maxCandidates),"enumeration bounds");
 const totalSteps=maxN+maxP,ring=Array(maxP+1),matches=[],witnesses=[],unresolved=[],checkpoints=[];
 const stats={testedStartPeriodPairs:0,controlMismatch:0,unsafePrefixOrPhase:0,decreasingRun:0,insufficientReserve:0,enumerationDeferred:0,enumeratedMasks:0,fullReturnFailures:0,certificates:0,controlMatches:0,maxHalfRunLength:0,maxHalfRunCount:0,numericSteps:0,foldedStepChecks:0,allFiniteSuccessorChecks:0,admissibilityChecks:0,badNextPalindromeChecks:0,bigIntChecks:0,palindromeTimes:[],badTimes:[]};
 const byPeriod=Array.from({length:maxP},(_,i)=>({p:i+1,pairs:0,controlMatches:0,masks:0,certificates:0}));
 let digits=[6,9,1],q=pairRow(digits),big=196n,palCount=0,badCount=0,prevFinite=null,prevBad=false;
 for(let t=0;t<=totalSteps;t++){
  assert(admissible(q),"admissible at "+t);stats.admissibilityChecks++;
  const runs=maximalRuns(q),center=trueCenter(q),pal=palindromeDigits(digits),bad=badRow(q);
  if(pal){palCount++;stats.palindromeTimes.push(t);}
  const state={n:t,runs,center,width:q.length,palCount,badBefore:badCount,key:""};state.key=controlKey(state);
  if(bad){badCount++;stats.badTimes.push(t);}
  if(t>0){assert(prevBad===pal,"BadWord/next palindrome at "+t);stats.badNextPalindromeChecks++;assert(equal(prevFinite,{runs:runs.map(r=>r.slice()),center}),"finite profile successor at "+t);stats.allFiniteSuccessorChecks++;}
  stats.maxHalfRunCount=Math.max(stats.maxHalfRunCount,runs.length);for(const r of runs)stats.maxHalfRunLength=Math.max(stats.maxHalfRunLength,r[1]);
  if(t<=bigIntThrough){assert(digits.slice().reverse().join("")===String(big),"BigInt numeric orbit at "+t);stats.bigIntChecks++;if(t<bigIntThrough)big+=BigInt(String(big).split("").reverse().join(""));}
  if(t>12){
   const pLow=Math.max(1,t-maxN),pHigh=Math.min(maxP,t-12);
   for(let p=pLow;p<=pHigh;p++){
    const n=t-p,start=ring[n%(maxP+1)],per=byPeriod[p-1];assert(start&&start.n===n,"ring at "+n);stats.testedStartPeriodPairs++;per.pairs++;
    if(start.key!==state.key){stats.controlMismatch++;continue;}
    stats.controlMatches++;per.controlMatches++;
    const K=2*p+3,rec={n,p,reserve:K,widthStart:start.width,widthEnd:state.width,runCount:runs.length,category:null,forced:[],optional:[],masks:0};matches.push(rec);
    if(start.palCount!==0||state.badBefore!==start.badBefore){rec.category="PREFIX_OR_PHASE_UNSAFE";stats.unsafePrefixOrPhase++;continue;}
    let decreasing=false,shortChanged=false;
    for(let i=0;i<runs.length;i++){const a=start.runs[i][1],b=runs[i][1];if(b<a)decreasing=true;if(a!==b){rec.forced.push(i);if(a<K)shortChanged=true;}else if(a>=K)rec.optional.push(i);}
    if(decreasing){rec.category="SOME_RUN_DECREASES";stats.decreasingRun++;continue;}
    if(shortChanged){rec.category="CHANGED_RUN_BELOW_REQUIRED_RESERVE";stats.insufficientReserve++;continue;}
    const masks=2**rec.optional.length;
    if(rec.optional.length>maxOptional||stats.enumeratedMasks+masks>maxCandidates){rec.category="EXPLICIT_ENUMERATION_LIMIT";stats.enumerationDeferred++;unresolved.push({...rec,requiredMasks:String(masks)});continue;}
    rec.category="EXHAUSTIVE_MARK_ENUMERATION";rec.masks=masks;
    for(let mask=0;mask<masks;mask++){
     const chosen=new Set(rec.forced);rec.optional.forEach((pos,j)=>{if(Math.floor(mask/2**j)%2===1)chosen.add(pos);});
     const initial={runs:start.runs.map(([a,m],i)=>[a,chosen.has(i)?null:m]),center:start.center};assert(fits(initial,start,K),"initial Fits");
     let profile=initial;const chain=[initial];
     for(let r=1;r<=p;r++){profile=profileSuccessor(profile);chain.push(profile);const actual=r===p?state:ring[(n+r)%(maxP+1)];assert(actual&&actual.n===n+r,"phase ring");assert(fits(profile,actual,K-2*r),"symbolic/actual reserve at "+n+"+"+r);}
     stats.enumeratedMasks++;per.masks++;if(!equal(profile,initial)){stats.fullReturnFailures++;continue;}
     const stockPositions=[...chosen].sort((a,b)=>a-b);assert(stockPositions.every(i=>start.runs[i][1]<=state.runs[i][1]),"dominance");
     stats.certificates++;per.certificates++;
     witnesses.push({n,p,reserve:K,threshold:0,profile:initial,initialRuns:start.runs,terminalRuns:state.runs,stockPositions,stockDelta:stockPositions.map(i=>state.runs[i][1]-start.runs[i][1]),phaseProfiles:chain,phaseSafety:true,inclusiveNumericPrefix:true});
    }
   }
  }
  ring[t%(maxP+1)]=state;
  if(t%checkpointEvery===0||t===totalSteps){checkpoints.push({n:t,width:q.length,runCount:runs.length,maxRun:Math.max(0,...runs.map(x=>x[1])),firstDigitsMSF:digits.slice(-32).reverse().join(""),lastDigitsMSF:digits.slice(0,32).reverse().join(""),pairChecks:stats.testedStartPeriodPairs,controlMatches:stats.controlMatches,masks:stats.enumeratedMasks});if(onProgress)await onProgress(checkpoints[checkpoints.length-1]);}
  if(t<totalSteps){prevFinite=profileSuccessor({runs:runs.map(r=>r.slice()),center});prevBad=bad;const nextDigits=digitStep(digits),nextQ=foldedStep(q);assert(equal(nextQ,pairRow(nextDigits)),"folded/numeric next row at "+t);stats.foldedStepChecks++;stats.numericSteps++;digits=nextDigits;q=nextQ;}
 }
 assert(stats.testedStartPeriodPairs===(maxN-11)*maxP,"complete n,p grid");
 return {schema:"P196_LITERAL196_FINITE_SUPPLIED_PROFILE_SEARCH_V1",status:unresolved.length===0?"COMPLETE_DECLARED_FINITE_GRID":"PARTIAL_EXPLICIT_ENUMERATION_LIMIT",proofStatus:"EXACT_CLOUD_ARITHMETIC_EVIDENCE_NOT_LEAN_KERNEL_CHECKED",config,stats,byPeriod,controlMatchedPairs:matches,unresolved,witnesses,checkpoints,terminal:{n:totalSteps,digitsMSF:digits.slice().reverse().join(""),fullPairRow:q,runs:maximalRuns(q),center:trueCenter(q)},scope:"Only 12<=n<=maxN and 1<=p<=maxP, threshold=0. No global absence claim."};
}
