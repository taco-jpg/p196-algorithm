"use strict";
function halfOfDigits(s){let w="";for(let i=0;i<(s.length>>1);i++)w+=String.fromCharCode(65+Number(s[i])+Number(s[s.length-1-i]));return{half:w,center:s.length%2?2*Number(s[s.length>>1]):null,width:s.length};}
function subsequence(a,b){let j=0;const positions=[];for(let i=0;i<a.length;i++){while(j<b.length&&b.charCodeAt(j)!==a.charCodeAt(i))j++;if(j===b.length)return null;positions.push(j++);}let gaps=0,last=-1;for(const p of positions){if(p>last+1)gaps++;last=p;}if(last+1<b.length)gaps++;return{positions,gaps,added:b.length-a.length};}
function scan(config,rows){
 if(rows.length!==config.maxN+config.maxP+1||rows.some((r,i)=>r.n!==i))throw Error("exact saved row coverage");
 const words=rows.map(r=>halfOfDigits(r.digitsMSF)),counts={pairs:0,centerMismatch:0,sameCenter:0,subsequenceFailure:0,subsequenceMatches:0},hits=[],witnesses=[],byGaps={};
 for(let n=0;n<=config.maxN;n++)for(let p=1;p<=config.maxP;p++){
  counts.pairs++;const a=words[n],b=words[n+p];
  if(a.center!==b.center){counts.centerMismatch++;continue;}counts.sameCenter++;
  const h=subsequence(a.half,b.half);if(h===null){counts.subsequenceFailure++;continue;}
  counts.subsequenceMatches++;hits.push({n,p,gaps:h.gaps,added:h.added});byGaps[h.gaps]=(byGaps[h.gaps]||0)+1;
  if(witnesses.length<32)witnesses.push({n,p,center:a.center,widthStart:a.width,widthEnd:b.width,sourceHalf:Array.from(a.half,c=>c.charCodeAt(0)-65),targetHalf:Array.from(b.half,c=>c.charCodeAt(0)-65),...h});
 }
 if(counts.pairs!==(config.maxN+1)*config.maxP||counts.centerMismatch+counts.sameCenter!==counts.pairs||counts.subsequenceFailure+counts.subsequenceMatches!==counts.sameCenter)throw Error("complete partition");
 return{schema:"P196_SAVED_EARLY_HALF_SUBSEQUENCE_SCAN_V1",status:"COMPLETE_DECLARED_FINITE_GRID",proof_status:"CLOUD_FINITE_TEST_NOT_KERNEL_EVALUATION",config,counts,byGaps,hits,witnesses,scope:"Only the weaker same-center ordered-subsequence necessary condition is checked. The displayed greedy embeddings do not assert minimum insertion-block count, repeated motif alignment, phase closure, state-loop closure, or safety. No decimal arithmetic is recomputed."};
}
