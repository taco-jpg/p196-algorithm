function exploreFourNineFourteenPredecessors() {
  const output=[];
  let transitionsTested=0;
  for(let b=0;b<=1;b++)for(let f=0;f<=1;f++)for(let v=0;v<=1;v++)for(let g=0;g<=1;g++){
    const target=[4,9+5*b,10+2*v+(1-b)*f*v];
    let states=[{p:[],lo:[0],hi:[g]}];
    for(let i=0;i<3;i++){
      const next=[];
      for(const s of states)for(let x=0;x<=18;x++)for(let h=0;h<=1;h++){
        transitionsTested++;
        if(i===0&&x===0)continue;
        if(s.hi[i]!==Math.floor((x+h)/10))continue;
        const a=Math.floor((x+s.lo[i])/10);
        const y=g===0?(x+s.lo[i])%10+(x+h)%10:
          i===0?x%10+1:(x+s.lo[i])%10+(s.p[i-1]+s.hi[i])%10;
        if(y!==target[i])continue;
        next.push({p:s.p.concat(x),lo:s.lo.concat(a),hi:s.hi.concat(h)});
      }
      states=next;
    }
    output.push({b,f,v,g,target,predecessors:states});
  }
  return {schema:"p196-new-four-nine-fourteen-local-predecessor-exploration-v1",
    status:"COMPUTATIONAL_EVIDENCE_ONLY",bounds:{b:[0,1],f:[0,1],v:[0,1],g:[0,1],each_input_column:[0,18],each_reflected_carry:[0,1],prefix_length:3},
    predicate:"Exact NG/G folded local emissions and both carry transitions; outer input positive; no central join or actual196 occurrence asserted.",
    transitionsTested,output,native_actions:0,original196_status:"UNDECIDED"};
}