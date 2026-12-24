function nongrowthOddPredecessors(target,limit=5000){
 const k=(target.length-1)/2;let states=[{low:0,high:0,half:[],ports:[]}];
 for(let i=0;i<k;i++){const next=[];for(const s of states)for(let q=0;q<=18;q++){if(i===0&&!q)continue;for(let b=0;b<=1;b++){if(Math.floor((q+b)/10)!==s.high)continue;const low=Math.floor((q+s.low)/10),out=2*q+s.low+b-10*(low+s.high);if(out===target[i])next.push({low,high:b,half:[...s.half,q],ports:[...s.ports,b]});}}states=next;if(!states.length)return {result:[],failedAt:i,truncated:false};if(states.length>limit)return{result:[],failedAt:i,truncated:true,count:states.length};}
 const result=[];for(const s of states)for(let z=0;z<=18;z+=2){if(Math.floor((z+s.low)/10)===s.high&&2*((z+s.low)%10)===target[k])result.push({word:[...s.half,z,...[...s.half].reverse()],ports:s.ports,centre:z});}
 return{result,failedAt:result.length?null:k,truncated:false};
}
