function eightEightTenRowGapMonitorCore() {
  "use strict";
  const WORD=Object.freeze([8,8,17,16,14,9,0,0,0,7]);
  const LOW=Object.freeze([0,0,0,1,0,1,0,0,0]);
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  // Exact FiniteEightEightTenRowGapMonitor.predicate.
  // Only offset0 requires even phase. The tenth-row inlet is free.
  function predicate(j,x){
    need(nat(j)&&j<10&&validToken(x),"eight-eight predicate domain");
    return x.v===WORD[j]&&(j!==0||x.p%2===0)&&(j===9||x.l===LOW[j]);
  }
  // Fin14:0 is empty,1..9 are singleton proper prefixes,
  // 10 is the simultaneous set{1,2}, and11..13 decode to empty.
  function decode(q,k){
    need(nat(q)&&q<14&&nat(k),"eight-eight decoder domain");
    return k>0&&k<10&&(k===q||(q===10&&(k===1||k===2)));
  }
  function step(q,x){
    need(nat(q)&&q<14&&validToken(x),"eight-eight transition domain");
    const hit=q===9&&predicate(9,x)?1:0;
    let next=0;
    if(predicate(0,x))next=q===1||q===10?10:1;
    else if(q===10){
      if(predicate(1,x))next=2;
      else if(predicate(2,x))next=3;
    }else if(q>0&&q<9&&predicate(q,x))next=q+1;
    return{next,hit};
  }
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===10&&tokens.every(validToken),"direct eight-eight domain");
    return tokens.every((x,j)=>predicate(j,x))?1:0;
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens)&&nat(initial)&&initial<14,"eight-eight scan domain");
    let q=initial;
    for(let i=0;i<tokens.length;i++){
      const s=step(q,tokens[i]);
      if(s.hit)return{hit_at:i,hit:1,state:s.next};
      q=s.next;
    }
    return{hit_at:-1,hit:0,state:q};
  }
  // Definitions only during preparation; checked inside the sole future body.
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0,unusedStates=0;
    for(let q=0;q<14;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<=10,"all outputs are live");
      for(let k=0;k<=10;k++){
        const logical=k>0&&k<10&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"exact all-overlap decoder step");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,9)&&predicate(9,x)),"exact eight-eight rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=10;k++)need(!decode(0,k),"empty reset");
    for(let q=11;q<14;q++)for(let k=0;k<=10;k++){need(!decode(q,k),"unused state decodes empty");unusedStates++;}
    for(let k=0;k<=10;k++)need(decode(10,k)===(k===1||k===2),"state10 retains both overlaps");
    return{transitions,decoderIdentities,rejectionIdentities,unusedStates,emptyReset:true,overlapState10:[1,2]};
  }
  return Object.freeze({WORD,LOW,predicate,decode,step,direct,scan,checkEncoding});
}
