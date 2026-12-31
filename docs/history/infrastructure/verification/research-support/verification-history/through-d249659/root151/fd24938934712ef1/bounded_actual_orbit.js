function boundedActual16840(limit){
  let n=196n;const hits=[],selected=[],lastRows=[];
  function reverse(x){return BigInt(x.toString().split("").reverse().join(""));}
  function head(s,k){const a=[];for(let i=0;i<Math.min(k,s.length);i++)a.push(Number(s[i])+Number(s[s.length-1-i]));return a;}
  for(let t=0;t<=limit;t++){
    const digits=n.toString(),prefix=head(digits,10);
    if(prefix.slice(0,4).join(",")==="16,8,4,0")hits.push({time:t,width:digits.length,value:digits,prefix10:prefix,previousRows:lastRows.slice()});
    if(t<8)selected.push({time:t,value:digits,prefix:prefix});
    lastRows.push({time:t,width:digits.length,value:digits,prefix10:prefix});if(lastRows.length>12)lastRows.shift();
    if(t<limit)n+=reverse(n);
  }
  return {schema:"p196-bounded-actual16840-occurrence-v1",seed:"196",limit,inclusive:true,recurrence:"n[t+1]=n[t]+reverseDecimal(n[t])",coefficient_orientation:"coefficient i is decimal digit i plus its reflected digit; either end gives the same column sum",hits,initial_sanity_rows:selected,final_time:limit,final_width:n.toString().length,final_value:n.toString(),qualification:"New bounded actual-orbit arithmetic after retained-source and issue searches. Finite absence is not a theorem. A hit would be a witness of this exact unrestricted actual prefix, not an inverse-state occurrence inference. No Lean, provider proof/certificate, object or workflow was executed."};
}