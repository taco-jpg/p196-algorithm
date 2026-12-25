function seventeenSixteenFourteenTwelveMonitorCore() {
  "use strict";
  const WORD=Object.freeze([17,16,14,9,0,0,0,7,15,5,11,2]);
  const LOW=Object.freeze([1,1,0,1,0,0,0,1,0,1,0]);
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  function predicate(j,x){
    need(nat(j)&&j<12&&validToken(x),"twelve-row predicate domain");
    return x.v===WORD[j]&&(j!==0||x.p%2===0)&&(j===11||x.l===LOW[j]);
  }
  function decode(q,k){
    need(nat(q)&&q<14&&nat(k),"twelve-row decoder domain");
    return k>0&&k<12&&k===q;
  }
  function step(q,x){
    need(nat(q)&&q<14&&validToken(x),"twelve-row transition domain");
    const hit=q===11&&predicate(11,x)?1:0;
    let next=0;
    if(predicate(0,x))next=1;
    else if(q>0&&q<11&&predicate(q,x))next=q+1;
    return{next,hit};
  }
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===12&&tokens.every(validToken),"direct twelve-row domain");
    return tokens.every((x,j)=>predicate(j,x))?1:0;
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens)&&nat(initial)&&initial<14,"twelve-row scan domain");
    let q=initial;
    for(let i=0;i<tokens.length;i++){
      const s=step(q,tokens[i]);
      if(s.hit)return{hit_at:i,hit:1,state:s.next};
      q=s.next;
    }
    return{hit_at:-1,hit:0,state:q};
  }
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0,unusedStates=0;
    for(let q=0;q<14;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<=11,"all outputs are live");
      for(let k=0;k<=12;k++){
        const logical=k>0&&k<12&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"exact singleton-prefix decoder step");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,11)&&predicate(11,x)),"exact twelve-row rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=12;k++)need(!decode(0,k),"empty reset");
    for(let q=12;q<14;q++)for(let k=0;k<=12;k++){need(!decode(q,k),"unused state decodes empty");unusedStates++;}
    return{transitions,decoderIdentities,rejectionIdentities,unusedStates,emptyReset:true,singletonPrefixes:true};
  }
  return Object.freeze({WORD,LOW,predicate,decode,step,direct,scan,checkEncoding});
}
