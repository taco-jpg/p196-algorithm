"use strict";
function nongrowingColumnPredecessor(seed) {
  const text=String(seed),digits=[...text].reverse().map(Number),L=digits.length;
  const target=digits.map((x,i)=>x+digits[L-1-i]);
  let frontier=new Map([["0,0",{low:0,high:0,columns:[],count:1n}]]);
  const trace=[];
  for(let i=0;i<Math.floor(L/2);i++){
    const next=new Map(),arcs=[];
    for(const s of frontier.values())for(let a=i===0?1:0;a<=18;a++)for(let inner=0;inner<=1;inner++){
      const lowSum=a+s.low,highSum=a+inner;
      if(Math.floor(highSum/10)!==s.high||lowSum%10+highSum%10!==target[i])continue;
      const low=Math.floor(lowSum/10),key=low+","+inner;
      arcs.push({from:[s.low,s.high],input:a,to:[low,inner]});
      if(next.has(key))next.get(key).count+=s.count;
      else next.set(key,{low,high:inner,columns:[...s.columns,a],count:s.count});
    }
    trace.push({cut:i,target:target[i],before:frontier.size,after:next.size,arcs});
    frontier=next;
  }
  const witnesses=[];
  for(const s of frontier.values()){
    const centres=L%2?[...Array(10)].map((_,i)=>2*i):[null];
    for(const a of centres){
      if(a===null?s.low!==s.high:(2*((a+s.low)%10)!==target[Math.floor(L/2)]||Math.floor((a+s.low)/10)!==s.high))continue;
      const columns=[...s.columns,...(a===null?[]:[a]),...s.columns.slice().reverse()];
      const preDigits=Array(L).fill(0);
      for(let i=0;i<Math.floor(L/2);i++){preDigits[L-1-i]=Math.min(9,columns[i]);preDigits[i]=columns[i]-preDigits[L-1-i];}
      if(a!==null)preDigits[Math.floor(L/2)]=a/2;
      const predecessor=preDigits.slice().reverse().join("");
      const rev=x=>BigInt(String(x).split("").reverse().join(""));
      const result=(BigInt(predecessor)+rev(predecessor)).toString();
      const rd=[...result].reverse().map(Number),actual=rd.map((x,i)=>x+rd[rd.length-1-i]);
      if(result.length!==L||JSON.stringify(actual)!==JSON.stringify(target))throw Error("Invalid witness");
      witnesses.push({predecessor,result,columns,centre:a,state:[s.low,s.high],pathCount:s.count.toString(),next:(BigInt(result)+rev(result)).toString()});
    }
  }
  return {seed:String(seed),width:L,target,trace,witnesses};
}
module.exports={nongrowingColumnPredecessor};
if(require.main===module)process.stdout.write(JSON.stringify(["99186369905700030000080","99186369909750030000080"].map(nongrowingColumnPredecessor),null,2)+"\n");
