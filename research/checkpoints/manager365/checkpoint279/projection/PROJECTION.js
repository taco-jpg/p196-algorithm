return function(){
const bit=x=>x===0||x===1;
const lowGuard=(v,l,b)=>(v===9&&l+b>=1)||(v!==9&&2*(v%10)+l+b<=9);
const modes=[];
for(const mode of [0,1]){
 const x0=mode===0?3:15, lowH1=mode;
 const correlated=[];
 for(let x1=0;x1<=18;x1++)for(let x2=0;x2<=18;x2++)
 for(let backH3=0;backH3<=1;backH3++)
 for(let backP3=0;backP3<=1;backP3++)
 for(let backG3=0;backG3<=1;backG3++)
 for(let backR3=0;backR3<=1;backR3++){
  const lowH2=Math.floor((x1+lowH1)/10);
  const backH2=Math.floor((x2+backH3)/10),backH1=Math.floor((x1+backH2)/10);
  if(mode===0&&backH1!==0)continue;
  const p1=mode===0?(x1+lowH1)%10+(x1+backH2)%10:
      (x1+lowH1)%10+(x0+backH1)%10;
  const p2=mode===0?(x2+lowH2)%10+(x2+backH3)%10:
      (x2+lowH2)%10+(x1+backH2)%10;
  const lowP1=0,lowP2=Math.floor(p1/10),lowP3=Math.floor((p2+lowP2)/10);
  const backP2=Math.floor((p2+backP3)/10),backP1=Math.floor((p1+backP2)/10);
  if(backP1!==1)continue;
  const g1=(p1+lowP1)%10+(p1+backP2)%10;
  const g2=(p2+lowP2)%10+(p2+backP3)%10;
  const lowG1=1,lowG2=Math.floor((g1+1)/10);
  const backG2=Math.floor((g2+backG3)/10),backG1=Math.floor((g1+backG2)/10);
  const r1=(g1+lowG1)%10+(13+backG1)%10;
  const r2=(g2+lowG2)%10+(g1+backG2)%10;
  const lowR1=0,lowR2=Math.floor(r1/10);
  const backR2=Math.floor((r2+backR3)/10),backR1=Math.floor((r1+backR2)/10);
  const bits=[lowH2,backH2,backH1,lowP2,lowP3,backP2,backP1,lowG2,backG2,backG1,lowR2,backR2,backR1];
  if(bits.some(x=>!bit(x)))throw Error("derived carry not binary");
  if(!lowGuard(4,0,backR1)||!lowGuard(r1,lowR1,backR2)||!lowGuard(r2,lowR2,backR3))continue;
  correlated.push({oldest:[x0,x1,x2],mode,inner_boundaries:[backH3,backP3,backG3,backR3],
    h:{low:[0,lowH1,lowH2],back:[mode,backH1,backH2,backH3]},
    p:{prefix:[6,p1,p2],low:[0,0,lowP2,lowP3],back:[0,1,backP2,backP3]},
    g:{prefix:[13,g1,g2],low:[0,1,lowG2],back:[1,backG1,backG2,backG3]},
    r:{prefix:[4,r1,r2],low:[0,0,lowR2],back:[0,backR1,backR2,backR3]},
    guards:[lowGuard(4,0,backR1),lowGuard(r1,0,backR2),lowGuard(r2,lowR2,backR3)]});
 }
 const triples=[...new Map(correlated.map(x=>[x.oldest.join(","),x.oldest])).values()];
 modes.push({mode,head:x0,correlated,triples,case_count:correlated.length,triple_count:triples.length});
}
return {schema:"exact-three-cell-necessary-projection-v1",modes,
 qualification:"This evaluates only the displayed local equations at fixed depth2 and SourceGuard indices0,1,2. Every inner boundary is one SAME carry per row. It does not generate a reachability, forward-closure, or inverse classifier, and does not assert full-word completion or actual occurrence."};
};