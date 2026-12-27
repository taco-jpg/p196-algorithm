"use strict";
function growingColumnPredecessor(seed) {
 const digits=[...String(seed)].reverse().map(Number),L=digits.length,N=L-1,target=digits.map((x,i)=>x+digits[L-1-i]);
 if(N%2!==0)throw Error("This bounded checker expects even predecessor width");
 let frontier=new Map([["0,1,1",{low:0,high:1,delay:1,columns:[],count:1n}]]);
 const trace=[];
 for(let i=0;i<N/2;i++){
  const next=new Map(),arcs=[];
  for(const s of frontier.values())for(let a=i===0?1:0;a<=18;a++)for(let inner=0;inner<=1;inner++){
   const lo=a+s.low,hi=a+inner;
   if(Math.floor(hi/10)!==s.high||lo%10+s.delay!==target[i])continue;
   const low=Math.floor(lo/10),delay=hi%10,key=[low,inner,delay].join(",");
   arcs.push({from:[s.low,s.high,s.delay],input:a,to:[low,inner,delay]});
   if(next.has(key))next.get(key).count+=s.count;
   else next.set(key,{low,high:inner,delay,columns:[...s.columns,a],count:s.count});
  }
  trace.push({cut:i,target:target[i],before:frontier.size,after:next.size,arcs});frontier=next;
 }
 const witnesses=[];
 for(const s of frontier.values()){
  if(s.low!==s.high||2*s.delay!==target[N/2])continue;
  const columns=[...s.columns,...s.columns.slice().reverse()],preDigits=Array(N).fill(0);
  for(let i=0;i<N/2;i++){preDigits[N-1-i]=Math.min(9,columns[i]);preDigits[i]=columns[i]-preDigits[N-1-i];}
  const predecessor=preDigits.slice().reverse().join(""),rev=x=>BigInt(String(x).split("").reverse().join(""));
  const result=(BigInt(predecessor)+rev(predecessor)).toString(),rd=[...result].reverse().map(Number),actual=rd.map((x,i)=>x+rd[rd.length-1-i]);
  if(result.length!==L||JSON.stringify(actual)!==JSON.stringify(target))throw Error("Invalid growing witness");
  witnesses.push({predecessor,result,columns,state:[s.low,s.high,s.delay],pathCount:s.count.toString(),next:(BigInt(result)+rev(result)).toString()});
 }
 return {seed:String(seed),predecessorWidth:N,width:L,target,trace,terminalStates:[...frontier.values()].map(({low,high,delay,columns,count})=>({low,high,delay,columns,count:count.toString()})),witnesses};
}
module.exports={growingColumnPredecessor};
if(require.main===module)process.stdout.write(JSON.stringify(["99186369905700030000080","99186369909750030000080"].map(growingColumnPredecessor),null,2)+"\n");
