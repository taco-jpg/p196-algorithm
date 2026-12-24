"use strict";
function independentBTwoOverflowCheck() {
  const grammar=[[[4,1]],[[9,1],[14,2]],[[14,3]],[[4,0],[9,3]]];
  const div10=x=>Math.floor(x/10), key=s=>s.join(",");
  const targetStep=(phase,left,right,y)=>{
    if(phase===0)return y===2?[[1,left,right]]:[];
    if(phase===1)return y===17?[[2,left,right]]:[];
    const out=[];
    for(const [a,l] of grammar[left]) if(a===y)
      for(let r=0;r<4;r++) for(const [b,t] of grammar[r])
        if(b===y&&t===right)out.push([2,l,r]);
    return out;
  };
  const initial=[0,1,1,0,1,1,0,0,0,2,2,0];
  const states=[initial], ids=new Map([[key(initial),0]]), parents=[null], edges=[];
  for(let index=0;index<states.length;index++){
    if(states.length>10000)throw Error("bounded audit state limit");
    const s=states[index], [l1,h1,d1,l2,h2,d2,ln,hn,phase,left,right,depth]=s;
    for(let a=depth===0?1:0;a<=18;a++)for(let b=0;b<=1;b++){
      if(div10(a+b)!==h1)continue;
      const x=(a+l1)%10+d1;
      for(let c=0;c<=1;c++){
        if(div10(x+c)!==h2)continue;
        const y=(x+l2)%10+d2;
        for(let e=0;e<=1;e++){
          if(div10(y+e)!==hn)continue;
          const z=(y+ln)%10+(y+e)%10;
          for(const [nextPhase,nextLeft,nextRight]of targetStep(phase,left,right,z)){
            const t=[div10(a+l1),b,(a+b)%10,div10(x+l2),c,(x+c)%10,div10(y+ln),e,nextPhase,nextLeft,nextRight,Math.min(3,depth+1)];
            let tid=ids.get(key(t));
            if(tid===undefined){tid=states.length;ids.set(key(t),tid);states.push(t);parents.push({from:index,input:a,ports:[b,c,e],outputs:[x,y,z]});}
            edges.push({from:index,to:tid,input:a,ports:[b,c,e],outputs:[x,y,z]});
          }
        }
      }
    }
  }
  const terminalChecks=[],accepting=[];
  for(let id=0;id<states.length;id++){
    const s=states[id], [l1,h1,d1,l2,h2,d2,ln,hn,phase,left,right,depth]=s;
    if(depth<3||phase!==2)continue;
    const oddCentre=2*d1;
    const firstCloses=l1===h1;
    const secondCloses=div10(oddCentre+l2)===h2;
    const finalInput=(oddCentre+l2)%10+d2;
    const attempts=[];
    if(firstCloses&&secondCloses)for(let e=0;e<=1;e++){
      const highOK=div10(finalInput+e)===hn;
      const lowOut=div10(finalInput+ln);
      const finalCloses=lowOut===e;
      const target=(finalInput+ln)%10+(finalInput+e)%10;
      const grammarEnds=targetStep(phase,left,right,target);
      const accepted=highOK&&finalCloses&&grammarEnds.some(t=>t[1]===t[2]);
      attempts.push({port:e,highOK,lowOut,finalCloses,target,grammarEnds,accepted});
      if(accepted)accepting.push({id,oddCentre,finalInput,port:e,target});
    }
    terminalChecks.push({id,firstCloses,secondCloses,oddCentre,finalInput,attempts});
  }
  return {schema:"p196-independent-two-overflow-B-product-v1",model:"O(even source) -> O(odd source) -> N(even source) -> reflected complete B grammar",state_order:["O1.low","O1.high","O1.delay","O2.low","O2.high","O2.delay","N.low","N.high","targetPhase","grammarLeft","grammarRight","min(depth,3)"],initial,grammar,states,parents,edges,terminalChecks,accepting,counts:{states:states.length,edges:edges.length,depth3:terminalChecks.length,firstCloses:terminalChecks.filter(t=>t.firstCloses).length,bothOverflowClose:terminalChecks.filter(t=>t.firstCloses&&t.secondCloses).length,finalCarryClose:terminalChecks.reduce((n,t)=>n+t.attempts.filter(a=>a.highOK&&a.finalCloses).length,0),accepting:accepting.length}};
}
console.log(JSON.stringify(independentBTwoOverflowCheck(), null, 2));
