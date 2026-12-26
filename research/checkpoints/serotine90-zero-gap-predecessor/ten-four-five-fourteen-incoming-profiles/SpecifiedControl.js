(function(){
  const n=10039224n;
  const rev=BigInt(n.toString().split("").reverse().join(""));
  const next=n+rev;
  const digits=x=>x.toString().split("").reverse().map(Number);
  const d=digits(n),e=digits(next),L=d.length;
  const q=d.map((x,i)=>x+d[L-1-i]),carry=[0];
  for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));
  const out=q.map((x,i)=>(x+carry[i])%10);
  if(carry[L])out.push(carry[L]);
  const target=e.map((x,i)=>x+e[e.length-1-i]);
  const representation=d.reduce((v,x,i)=>v+BigInt(x)*10n**BigInt(i),0n);
  const checks={
    specified_step:n.toString()==="10039224"&&rev.toString()==="42293001"&&next.toString()==="52332225",
    exact_representation:representation===n,
    source_canonical_digits:d.every(x=>0<=x&&x<10)&&d[L-1]>0&&L===8,
    source_admissible:q[0]>0&&q.every((x,i)=>x<=18&&x===q[L-1-i]&&(i!==L-1-i||x%2===0)),
    exact_forward_carries:JSON.stringify(carry)==="[0,0,0,0,1,1,0,0,0]",
    nongrowth:carry[L]===0,
    same_numeric_output_digits:JSON.stringify(out)===JSON.stringify(e),
    full_join:q.every((x,i)=>(x+carry[i])%10+(q[L-1-i]+carry[L-1-i])%10===target[i]),
    target_prefix:JSON.stringify(target.slice(0,4))==="[10,4,5,5]"
  };
  if(!Object.values(checks).every(Boolean))throw Error("Specified control failed");
  return {schema:"p196-specified-ng10455-control-v1",status:"EXACT_SINGLE_VALUE_ARITHMETIC_NOT_NATIVE_ACCEPTANCE",seed:n.toString(),reverse:rev.toString(),step:next.toString(),source_width:L,target_width:e.length,source_digits_low_first:d,target_digits_low_first:e,source_row:q,carry,target_row:target,checks,unknown_state_searches:0,actual196_occurrence_claim:false};
})