"use strict";
// One-row folded inverse only. Four carry states; at each state only
// the four outgoing carry pairs are solved algebraically.
function nongrowingOptions(target, low, high) {
 const out=[];
 for(let nextLow=0;nextLow<=1;nextLow++)for(let nextHigh=0;nextHigh<=1;nextHigh++) {
  const twice=target-low-nextHigh+10*(nextLow+high);
  if(twice<0||twice%2)continue;
  const x=twice/2;
  if(x>18||Math.floor((x+low)/10)!==nextLow||
     Math.floor((x+nextHigh)/10)!==high)continue;
  if((x+low)%10+(x+nextHigh)%10!==target)throw Error("scalar law");
  out.push({coefficient:x,nextLow,nextHigh});
 }
 return out;
}
function oneIncomingEvenRow(target) {
 if(target.length%2||target.some((x,i)=>x!==target[target.length-1-i]))throw Error("even symmetric target required");
 let frontier=new Map([[0,[]]]);const levels=[];
 for(let i=0;i<target.length/2;i++) {
  const next=new Map(),transitions=[];
  for(const[state,path]of frontier) {
   const low=Math.floor(state/2),high=state%2;
   for(const cell of nongrowingOptions(target[i],low,high)) {
    const to=2*cell.nextLow+cell.nextHigh;
    const edge={index:i,target:target[i],from:state,to,...cell};
    transitions.push(edge);if(!next.has(to))next.set(to,[...path,edge]);
   }
  }
  levels.push({index:i,target:target[i],before:[...frontier.keys()],after:[...next.keys()],transitions});
  frontier=next;
 }
 const accepted=[...frontier.entries()].filter(([state])=>state===0||state===3);
 return {levels,terminal:[...frontier.keys()],centreAccepted:accepted.map(([state,path])=>({state,path})),
  allSplitScope:"Every coefficient0..18 and carry pair0/1 is covered by solving the exact emission equation for each of four outgoing pairs.",
  graphCensus:false};
}
