function tenRowGapMonitorCore() {
  "use strict";
  const WORD=Object.freeze([8,12,5,9,0,0,0,7,15,5]);
  const LOW=Object.freeze([0,0,1,1,0,0,0,1,0]);
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  // Exact FiniteTenRowGapMonitor.predicate on offsets0..9.
  // Only the starting phase is constrained; the target inlet at9 is free.
  function predicate(j,x){
    need(nat(j)&&j<10&&validToken(x),"ten-row predicate domain");
    return x.v===WORD[j]&&(j!==0||x.p%2===0)&&(j===9||x.l===LOW[j]);
  }
  // Fin14 carrier:0 is empty,1..9 are proper prefix lengths,
  // and unused states10..13 decode to empty.
  function decode(q,k){
    need(nat(q)&&q<14&&nat(k),"ten-row decoder domain");
    return k>0&&k<10&&k===q;
  }
  function step(q,x){
    need(nat(q)&&q<14&&validToken(x),"ten-row transition domain");
    const hit=q===9&&predicate(9,x)?1:0;
    const next=predicate(0,x)?1:(q>0&&q<9&&predicate(q,x)?q+1:0);
    return{next,hit};
  }
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===10&&tokens.every(validToken),"direct ten-row domain");
    return tokens.every((x,j)=>predicate(j,x))?1:0;
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens)&&nat(initial)&&initial<14,"ten-row scan domain");
    let q=initial;
    for(let i=0;i<tokens.length;i++){
      const s=step(q,tokens[i]);
      if(s.hit)return{hit_at:i,hit:1,state:s.next};
      q=s.next;
    }
    return{hit_at:-1,hit:0,state:q};
  }
  // Defined here for the single reviewed invocation; never called in preparation.
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0,unusedStates=0;
    for(let q=0;q<14;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<=9,"all outputs are live");
      for(let k=0;k<=10;k++){
        const logical=k>0&&k<10&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"exact all-prefix decoder step");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,9)&&predicate(9,x)),"exact ten-row rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=10;k++)need(!decode(0,k),"empty reset");
    for(let q=10;q<14;q++)for(let k=0;k<=10;k++){need(!decode(q,k),"unused state decodes empty");unusedStates++;}
    return{transitions,decoderIdentities,rejectionIdentities,unusedStates,emptyReset:true};
  }
  return Object.freeze({WORD,LOW,predicate,decode,step,direct,scan,checkEncoding});
}

function seventeenTenRowGapMonitorCore() {
  "use strict";
  // Definitions only. Transition semantics delegate to the exact old Core10.
  const base=tenRowGapMonitorCore();
  const WORD=Object.freeze([17,12,5,9,0,0,0,7,15,5]),LOW=base.LOW;
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  function swapToken(x){
    need(validToken(x),"seventeen token domain");
    return{v:x.v===8?17:x.v===17?8:x.v,l:x.l,p:x.p};
  }
  function predicate(j,x){return base.predicate(j,swapToken(x));}
  function decode(q,k){return base.decode(q,k);}
  function step(q,x){return base.step(q,swapToken(x));}
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===10,"direct seventeen word domain");
    return base.direct(tokens.map(swapToken));
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens),"seventeen scan domain");
    return base.scan(tokens.map(swapToken),initial);
  }
  // Evaluated only during the future sole reviewed invocation.
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0,unusedStates=0;
    for(let q=0;q<14;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<=9,"all outputs are live");
      for(let k=0;k<=10;k++){
        const logical=k>0&&k<10&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"transported all-prefix decoder step");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,9)&&predicate(9,x)),"transported ten-row rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=10;k++)need(!decode(0,k),"empty reset");
    for(let q=10;q<14;q++)for(let k=0;k<=10;k++){need(!decode(q,k),"unused state decodes empty");unusedStates++;}
    return{transitions,decoderIdentities,rejectionIdentities,unusedStates,emptyReset:true};
  }
  return Object.freeze({WORD,LOW,predicate,decode,step,direct,scan,checkEncoding});
}
