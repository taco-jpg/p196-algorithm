function inversePrefix(out, growing) {
  let rows=[{prefix:[],low:[0],back:[growing?1:0],delay:null}];
  for(let i=0;i<out.length;i++){
    const next=[];
    for(const s of rows)for(let a=(i===0?1:0);a<=18;a++)for(let b=0;b<=1;b++){
      if(Math.floor((a+b)/10)!==s.back[i])continue;
      const c=Math.floor((a+s.low[i])/10);
      const emitted=growing?(i===0?a+1-10*c:(a+s.low[i])%10+s.delay):2*a+s.low[i]+b-10*(c+s.back[i]);
      if(emitted!==out[i])continue;
      next.push({prefix:[...s.prefix,a],low:[...s.low,c],back:[...s.back,b],delay:(a+b)%10});
    }
    rows=next;
  }
  return rows;
}

const first=[];for(const a of [0,1])for(const b of [0,1]){
 const output=[14,2+9*a,2+9*b],flat=inversePrefix(output,false),growth=inversePrefix(output,true);
 first.push({a,b,output,flat,growth,expected_source:[7,1+4*a,1+10*a+4*b],expected_low:[0,0,0,a],expected_back:[0,0,a,b]});
}
const second=[];for(const a of [0,1]){
 const output=[7,1+4*a],flat=inversePrefix(output,false),growth=inversePrefix(output,true);
 second.push({a,output,flat,growth,expected_source:[3,10+2*a],expected_low:[0,0,1],expected_back:[0,1,1]});
}
return {schema:"p196.specific-inverse-column-computation.v1",status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN",first,second,native_invocations:0,scope:"Exact bounded scalar prefix states only; full-word realizability and actual196 membership are not asserted."};
