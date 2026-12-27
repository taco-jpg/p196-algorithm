function inverseColumnWords(target,growth,cap=100000) {
 if(!Array.isArray(target)||target.some((x,i)=>!Number.isInteger(x)||x<0||x>18||x!==target[target.length-1-i]))throw Error("Invalid symmetric target");
 const N=target.length-growth;if(N<1)return {complete:true,words:[],layers:[]};
 let states=[{low:0,high:growth,delay:1,half:[]}];const layers=[];
 for(let i=0;i<Math.floor(N/2);i++){
  const next=[];
  for(const s of states)for(let a=i===0?1:0;a<=18;a++)for(let h=0;h<=1;h++){
   const low=a+s.low,high=a+h;
   if(Math.floor(high/10)!==s.high)continue;
   if(growth===0?low%10+high%10!==target[i]:low%10+s.delay!==target[i])continue;
   next.push({low:Math.floor(low/10),high:h,delay:high%10,half:[...s.half,a]});
   if(next.length>cap)return {complete:false,reason:"path_cap",cut:i,layers,partialCount:next.length,resume:{states_before:states,processed_parent:states.indexOf(s),processed_a:a,processed_h:h,next_states:next}};
  }
  layers.push({cut:i,target:target[i],before:states.length,after:next.length});states=next;
 }
 const unique=new Map();
 function retain(s,centre){
  const word=[...s.half,...(centre===null?[]:[centre]),...s.half.slice().reverse()];
  if(word[0]===0)return;
  const carry=[0],digits=[];
  for(const a of word){const v=a+carry.at(-1);digits.push(v%10);carry.push(Math.floor(v/10));}
  if(carry.at(-1)!==growth)throw Error("Growth verification failed");
  if(growth)digits.push(1);
  const actual=digits.map((x,i)=>x+digits[digits.length-1-i]);
  if(JSON.stringify(actual)!==JSON.stringify(target))throw Error("Whole-map verification failed");
  unique.set(word.join(","),word);
 }
 for(const s of states){
  if(N%2===0){if(s.low===s.high&&(growth===0||2*s.delay===target[N/2]))retain(s,null);}
  else for(let d=0;d<=9;d++){
   const a=2*d,v=a+s.low;
   if(Math.floor(v/10)!==s.high)continue;
   if(growth===0?2*(v%10)!==target[Math.floor(N/2)]:v%10+s.delay!==target[Math.floor(N/2)])continue;
   retain(s,a);
  }
 }
 return {complete:true,oldWidth:N,growth,layers,words:[...unique.values()]};
}
