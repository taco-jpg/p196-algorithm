function actualColumnsNext(q){
 const carry=[0];for(const x of q)carry.push(Math.floor((x+carry.at(-1))/10));
 const overflow=carry.at(-1),digits=q.map((x,i)=>(x+carry[i])%10);if(overflow)digits.push(overflow);
 const next=digits.map((x,i)=>x+digits[digits.length-1-i]);return {carry,overflow,width:digits.length,next};
}
const models=[];
for(let p=0;p<2;p++)for(let a=0;a<2;a++)for(let r=0;r<2;r++)for(const center of [10,12,14,16,18]){
 const S=[10,6+9*p,1+9*a,7+9*r,2,9,center,9,2,7+9*r,1+9*a,6+9*p,10];
 const stepS=actualColumnsNext(S),R=stepS.next,stepR=actualColumnsNext(R),P=stepR.next,stepP=actualColumnsNext(P),C=stepP.next;
 models.push({p,a,r,center,S,stepS,R,stepR,P,stepP,C,root59101599:C.slice(0,6).join(",")==="5,9,10,15,9,9"});
}
return models;
