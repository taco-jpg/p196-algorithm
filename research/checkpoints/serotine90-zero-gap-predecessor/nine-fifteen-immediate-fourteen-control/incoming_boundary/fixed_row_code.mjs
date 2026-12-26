function fixedImmediateFourteenIncoming(target,seedDigits){
 if(target.length!==46||target.some((x,i)=>x!==target[45-i]))throw Error("fixed symmetric46 row required");
 let frontier=new Map([["0,0",{low:0,high:0,path:[]}]]);
 const stages=[];
 for(let i=0;i<23;i++){
  const next=new Map(),edges=[];
  for(const st of frontier.values())for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
   if(i===0&&x===0)continue;
   if(Math.floor((x+z)/10)!==st.high)continue;
   const lowNext=Math.floor((x+st.low)/10);
   const emission=(x+st.low)%10+(x+z)%10;
   if(emission!==target[i])continue;
   const dst=lowNext+","+z;
   edges.push({from:[st.low,st.high],coefficient:x,highNext:z,to:[lowNext,z],emission});
   if(!next.has(dst))next.set(dst,{low:lowNext,high:z,path:[...st.path,x]});
  }
  stages.push({index:i,target:target[i],incoming_states:[...frontier.values()].map(s=>[s.low,s.high]),edges,outgoing_states:[...next.values()].map(s=>[s.low,s.high])});
  frontier=next;
  if(frontier.size===0)break;
 }
 const survivors=[...frontier.values()].filter(s=>s.path.length===23&&s.low===s.high).map(s=>{
  const row=[...s.path,...[...s.path].reverse()],c=[0],digits=[];
  for(let i=0;i<46;i++){digits.push((row[i]+c[i])%10);c.push(Math.floor((row[i]+c[i])/10));}
  const nextRow=digits.map((x,i)=>x+digits[45-i]);
  if(c[46]!==0||JSON.stringify(nextRow)!==JSON.stringify(target))throw Error("survivor verification");
  return {...s,row,carry:c,reached_digits:digits,reached_number:[...digits].reverse().join("")};
 });
 const outerNG=[];
 for(let x=1;x<=18;x++)for(let z=0;z<=1;z++){
  if(Math.floor((x+z)/10)!==0)continue;
  const d0=x%10,dm=(x+z)%10;
  if(d0+dm===target[0])outerNG.push({source_outer:x,reflected_carry:z,low_digit:d0,high_digit:dm,exact_seed_match:d0===seedDigits[0]&&dm===seedDigits[45]});
 }
 const exact_seed_outer_possible=outerNG.some(x=>x.exact_seed_match);
 return {schema:"p196-fixed-immediate-fourteen-one-incoming-test-v1",scope:"One exact symmetric46 pair row; nongrowing predecessor finite low/high-bit transfer. Growing predecessor cannot emit outer14 because its outer output is at most10.",target_row:target,seed_digits:seedDigits,outerNG,exact_seed_outer_possible,stages,survivors,accepted:false,native:false,broader_branch_claim:false};
}