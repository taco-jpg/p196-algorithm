function fourSixEighteenMonitorCore() {
  "use strict";
  const WORD=Object.freeze([4,6,14,9,0,0,0,7,15,5,11,4,8,16,14,10,2,2]);
  const FIXED_LOW=Object.freeze({offset:6,value:0});
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const validToken=x=>x&&nat(x.v)&&x.v<=18&&(x.l===0||x.l===1)&&nat(x.p)&&x.p<6;
  function predicate(j,x){
    need(nat(j)&&j<18&&validToken(x),"eighteen-row predicate domain");
    return x.v===WORD[j]&&(j!==0||x.p%2===0)&&(j!==FIXED_LOW.offset||x.l===FIXED_LOW.value);
  }
  function decode(q,k){
    need(nat(q)&&q<19&&nat(k),"eighteen-row decoder domain");
    return k>0&&k<18&&((q<18&&k===q)||(q===18&&(k===1||k===12)));
  }
  function step(q,x){
    need(nat(q)&&q<19&&validToken(x),"eighteen-row transition domain");
    const hit=q===17&&predicate(17,x)?1:0;
    let next=0;
    if(predicate(0,x))next=q===11?18:1;
    else if(q===18){
      if(predicate(1,x))next=2;
      else if(predicate(12,x))next=13;
    }else if(q>0&&q<17&&predicate(q,x))next=q+1;
    return{next,hit};
  }
  function direct(tokens){
    need(Array.isArray(tokens)&&tokens.length===18&&tokens.every(validToken),"direct eighteen-row domain");
    return tokens.every((x,j)=>predicate(j,x))?1:0;
  }
  function scan(tokens,initial=0){
    need(Array.isArray(tokens)&&nat(initial)&&initial<19,"eighteen-row scan domain");
    let q=initial;
    for(let i=0;i<tokens.length;i++){
      const s=step(q,tokens[i]);
      if(s.hit)return{hit_at:i,hit:1,state:s.next};
      q=s.next;
    }
    return{hit_at:-1,hit:0,state:q};
  }
  function checkEncoding(){
    let transitions=0,decoderIdentities=0,rejectionIdentities=0,overlapIdentities=0;
    for(let q=0;q<19;q++)for(let v=0;v<19;v++)for(let l=0;l<2;l++)for(let p=0;p<6;p++){
      const x={v,l,p},s=step(q,x);transitions++;
      need(s.next>=0&&s.next<=18,"all outputs are live");
      for(let k=0;k<=18;k++){
        const logical=k>0&&k<18&&predicate(k-1,x)&&(k===1||decode(q,k-1));
        need(decode(s.next,k)===logical,"exact all-prefix decoder step including overlap");
        decoderIdentities++;
      }
      need(Boolean(s.hit)===(decode(q,17)&&predicate(17,x)),"exact eighteen-row rejection");
      rejectionIdentities++;
    }
    for(let k=0;k<=18;k++){
      need(!decode(0,k),"empty reset");
      need(decode(18,k)===(k===1||k===12),"exact two-prefix overlap state");
      overlapIdentities++;
    }
    return{transitions,decoderIdentities,rejectionIdentities,overlapIdentities,emptyReset:true,allPrefixIdentity:true};
  }
  return Object.freeze({WORD,FIXED_LOW,predicate,decode,step,direct,scan,checkEncoding});
}
