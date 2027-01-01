"use strict";
function recoverLengthNineRow(resume){
 const target=21959;let d=Uint8Array.from(Array.from(resume.digitsMSF).reverse(),x=>Number(x)),big=BigInt(resume.digitsMSF);
 if(resume.n!==20064)throw Error("exact resume index");
 for(let n=resume.n;n<target;n++){
  const e=new Uint8Array(d.length+1);let c=0;
  for(let i=0;i<d.length;i++){const z=d[i]+d[d.length-1-i]+c;e[i]=z%10;c=(z/10)|0;}
  e[d.length]=c;d=c?e:e.slice(0,d.length);
  big+=BigInt(String(big).split("").reverse().join(""));
  if(Array.from(d).reverse().join("")!==String(big))throw Error("independent numeric mismatch "+(n+1));
 }
 const fullPairRow=Array.from(d,(x,i)=>x+d[d.length-1-i]),half=fullPairRow.slice(0,d.length>>1);
 const start=2967,length=9;
 if(d.length!==9117||!half.slice(start,start+length).every(x=>x===9)||half[start-1]===9||half[start+length]===9)throw Error("exact maximal nine-run");
 return{schema:"P196_LITERAL196_EXACT_LENGTH9_ROW_V1",status:"EXACT_TWO_ENGINE_FINITE_ARITHMETIC_WITNESS",proof_status:"NOT_LEAN_KERNEL_EVALUATION",resumed_from:resume.source,n:target,width:d.length,digitsMSF:String(big),fullPairRow,half,center:fullPairRow[d.length>>1],run:{start,length,coefficient:9,left:half[start-1],right:half[start+length]},independentBigIntSteps:target-resume.n,scope:"A literal196 half-run of length9 disproves extending the observed maximum8 to all later rows. It does not disprove a bound10 or prove an all-time bound."};
}
