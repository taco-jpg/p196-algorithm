function seventeenEightSixteenTwelveMonitorCore() {
  "use strict";
  const WORD=Object.freeze([17,8,17,8,17,16,14,9,0,0,0,8]);
  const LOW=Object.freeze([0,1,0,0,0,1,0,1,0,0,0]);
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  function predicate(j,x){
    need(nat(j)&&j<12&&validToken(x),"W12 predicate domain");
    return x.v===WORD[j]&&x.p%2===j%2&&(j===11||x.l===LOW[j]);
  }
  function decode(q,k){
    need(nat(q)&&q<12&&nat(k),"W12 decoder domain");
    return k>0&&k<12&&(k===q||((q===3||q===5)&&k===1));
  }
  function step(q,x){
    need(nat(q)&&q<12&&validToken(x),"W12 transition domain");
    const hit=q===11&&predicate(11,x)?1:0,head=()=>predicate(0,x)?1:0;
    let next;
    if(q===3)next=predicate(3,x)?4:predicate(1,x)?2:head();
    else if(q===5)next=predicate(5,x)?6:predicate(1,x)?2:head();
    else if(q>0&&q<11)next=predicate(q,x)?q+1:head();
    else next=head();
    return{next,hit};
  }
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===12&&tokens.every(validToken),"direct W12 domain");
    return tokens.every((x,j)=>predicate(j,x))?1:0;
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens)&&nat(initial)&&initial<12,"W12 scan domain");
    let q=initial;
    for(let i=0;i<tokens.length;i++){
      const s=step(q,tokens[i]);
      if(s.hit)return{hit_at:i,hit:1,state:s.next};
      q=s.next;
    }
    return{hit_at:-1,hit:0,state:q};
  }
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0;
    for(let q=0;q<12;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<12,"all outputs are valid states");
      for(let k=0;k<=12;k++){
        const logical=k>0&&k<12&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"exact W12 all-prefix decoder step");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,11)&&predicate(11,x)),"exact W12 rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=12;k++)need(!decode(0,k),"empty reset");
    need(decode(3,1)&&decode(3,3)&&decode(5,1)&&decode(5,5),"two composite prefix states");
    need(decode(4,4)&&!decode(4,2),"inlet mismatch removes length two from state four");
    return{transitions,decoderIdentities,rejectionIdentities,emptyReset:true,allPrefixIdentity:true};
  }
  return Object.freeze({WORD,LOW,predicate,decode,step,direct,scan,checkEncoding});
}
