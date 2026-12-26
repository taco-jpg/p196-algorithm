(function(){
function evaluate(seed){
 let n=BigInt(seed);const states=[];
 for(let time=0;time<=4;time++){
  const digits=n.toString().split("").reverse().map(Number),L=digits.length;
  const pairs=digits.map((x,i)=>x+digits[L-1-i]),carry=[0];
  for(const x of pairs)carry.push(Math.floor((x+carry.at(-1))/10));
  const out=pairs.map((x,i)=>(x+carry[i])%10);
  if(carry[L]===1)out.push(1);
  const nextPairs=out.map((x,i)=>x+out[out.length-1-i]);
  states.push({time,value:n.toString(),width:L,digits_lsf:digits,paired:pairs,carries:carry,clock:carry[L],next_width:out.length,next_paired:nextPairs,mod11:Number(n%11n),mod3:Number(n%3n)});
  if(time<4)n+=BigInt(n.toString().split("").reverse().join(""));
 }
 const joins=states.slice(0,4).map((s,i)=>JSON.stringify(s.next_paired)===JSON.stringify(states[i+1].paired)&&s.next_width===states[i+1].width);
 return {seed,states,all_four_full_joins:joins.every(Boolean),target_prefix:states[4].paired.slice(0,4),matches104189:JSON.stringify(states[4].paired.slice(0,4))==="[10,4,18,9]"};
}
const original=evaluate("1000900995549"),specified=evaluate("1000907995549");
if(!original.all_four_full_joins||!specified.all_four_full_joins||!original.matches104189)throw Error("fixed control verification");
if(BigInt(specified.seed)-BigInt(original.seed)!==7n*10n**6n)throw Error("requested literal delta");
return {schema:"p196-two-specified-central-digit-controls-v1",status:"FIXED_INPUT_ARITHMETIC_ONLY",original,specified,requested_delta:"7*10^6",search_performed:false,conclusion:"The original control survives. The specified mod11=0/mod3=1 seed fails104189: final paired prefix is10/4/18/8. All four actual joins remain exact; no stronger104189 control is claimed."};
})