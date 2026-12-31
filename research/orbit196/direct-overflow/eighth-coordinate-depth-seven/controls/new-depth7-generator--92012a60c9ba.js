return function newDepthSevenRows(selected,existingKeys,originalKeys,completed,start,count){
 const sub=(a,b)=>Math.max(0,a-b),carry=(a,b)=>Math.floor((a+b)/10),low=(a,b)=>(a+b)%10;
 function fn(p,x,y){if(!p.length)return[[]];const[v,...rest]=p,out=[];
  for(let b=0;b<2;b++)for(let z=0;z<2;z++){const a=Math.floor(sub(sub(v+10*(b+y),x),z)/2);
   if(a<19&&carry(a,x)===b&&carry(a,z)===y&&v===low(a,x)+low(a,z))for(const tail of fn(rest,b,z))out.push([a,...tail]);}
  return out;
 }
 function fg(p,prev,x,y){if(!p.length)return[0,1].some(z=>carry(prev,z)===y)?[[]]:[];const[v,...rest]=p,out=[];
  for(let b=0;b<2;b++)for(let z=0;z<2;z++){const a=sub(sub(sub(v+10*y,prev),z)+10*b,x);
   if(a<19&&carry(a,x)===b&&carry(prev,z)===y&&v===low(a,x)+low(prev,z))for(const tail of fg(rest,a,b,z))out.push([a,...tail]);}
  return out;
 }
 function fast(p){const no=fn(p,0,0).filter(w=>w[0]>0);if(!p.length||p[0]<1||p[0]>10)return no;const a=p[0]<=9?p[0]+9:9;return no.concat(fg(p.slice(1),a,carry(a,0),1).map(w=>[a,...w]));}
 function sn(p,x,y){if(!p.length)return[[]];const[v,...rest]=p,out=[];
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&v===low(a,x)+low(a,z))for(const tail of sn(rest,carry(a,x),z))out.push([a,...tail]);return out;}
 function sg(p,prev,x,y){if(!p.length)return[0,1].some(z=>carry(prev,z)===y)?[[]]:[];const[v,...rest]=p,out=[];
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(prev,z)===y&&v===low(a,x)+low(prev,z))for(const tail of sg(rest,a,carry(a,x),z))out.push([a,...tail]);return out;}
 function slow(p){const no=sn(p,0,0).filter(w=>w[0]>0);if(!p.length||p[0]<1||p[0]>10)return no;const a=p[0]<=9?p[0]+9:9;return no.concat(sg(p.slice(1),a,carry(a,0),1).map(w=>[a,...w]));}

 const sig=w=>w.join(","),wordCode=w=>w.reduce((a,x)=>19*a+x,1),headCode=w=>w.slice(0,3).reduce((a,x)=>19*a+x,1);
 const existing=new Set(existingKeys),allowed=new Set(originalKeys),done=new Set(completed.map(r=>sig(r.word))),added=[],skipped=[];
 let fast_calls=0,slow_calls=0;
 for(let i=start;i<Math.min(start+count,selected.length);i++){
  const item=selected[i],word=item.word,k=sig(word);
  if(existing.has(k)||done.has(k)){skipped.push({index:i,word,reason:existing.has(k)?"EXISTING_CACHE":"ALREADY_COMPLETED"});continue;}
  if(item.depth!==7||word.length!==7)throw Error("outside authorized depth-seven scope");
  const all=fast(word);fast_calls++;const ordinary_all=slow(word);slow_calls++;
  const norm=ws=>JSON.stringify(ws.map(sig).sort()),agree=norm(all)===norm(ordinary_all);
  if(!agree)throw Error("independent original fast/slow mismatch at"+k);
  const edges=[...new Map(all.filter(w=>allowed.has(headCode(w))).map(w=>[sig(w),w])).values()],blocked=all.filter(w=>!allowed.has(headCode(w)));
  added.push({word,key:wordCode(word),all,ordinary_all,edges,blocked,fast_slow_agree:agree,authorized_depth:7,initial_eighth_states:item.states});done.add(k);
 }
 return{schema:"P196_C1A1_LIVE_DEPTH7_NEW_ROWS_BATCH_V1",start,count,selected_count:selected.length,added,skipped,fast_calls,slow_calls,existing_inverse_calls:0,qualification:"Only previously missing selected c1a1 eighth-filter depth7 words. Whole fast and ordinary inverse lists retained; original4194 membership only filters edges. Computational only until ordinary Lean exact-row certificate checks."};
};
