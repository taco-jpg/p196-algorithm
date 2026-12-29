"use strict";
function checkCorrectedGrowingCells() {
 const failures=[],second=[],third=[];let assignments=0,eligible=0;
 for(let x=0;x<=18;x++)for(let u=0;u<=1;u++){assignments++;if(Math.floor((x+u)/10)!==1||x%10+(9+1)%10!==2)continue;eligible++;second.push({x,u});if(x!==12)failures.push({cell:"second",x,u});}
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){assignments++;if(Math.floor((x+v)/10)!==u||(x+1)%10+(12+u)%10!==7+9*b)continue;eligible++;third.push({x,b,u,v});if(b!==0||x!==4+9*u||Math.floor((x+1)/10)!==u)failures.push({cell:"third",x,b,u,v});}
 const witnesses=[[9,12,4,12,9],[9,12,4,4,12,9],[9,12,13,13,12,9]].map(q=>{
   const carry=[0],digits=[];for(let i=0;i<q.length;i++){digits.push((q[i]+carry[i])%10);carry.push(Math.floor((q[i]+carry[i])/10));}
   if(carry[q.length])digits.push(carry[q.length]);const emitted=digits.map((d,i)=>d+digits[digits.length-1-i]);
   const admissible=q[0]>0&&q.every((v,i)=>v<=18&&v===q[q.length-1-i]&&(i!==q.length-1-i||v%2===0));
   const u=carry[q.length-2],v=carry[q.length-3],ok=admissible&&carry[q.length]===1&&JSON.stringify(emitted.slice(0,3))==="[10,2,7]"&&(q.length===5?u===0&&v===1&&emitted[3]===7:v===u&&emitted[3]===8);
   if(!ok)failures.push({cell:"short-width",q,carry,emitted});
   return{q,carry,emitted,u,v,admissible,actual196_occurrence_asserted:false};
 });
 return{schema:"p196-corrected-growing-emission-diagnostic-v1",assignments,eligible,failures,second,third,witnesses,qualification:"First reflected emission uses carry(L-1)=1. One fresh corrected-model diagnostic; not Lean acceptance or an actual196 occurrence proof."};
}
module.exports={checkCorrectedGrowingCells};
