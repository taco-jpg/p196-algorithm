(function checkFiniteRowBounds(records){
 const all=[],failures=[];let total=0;
 for(const chain of records)for(const row of chain.steps){
  const assignments=[];const walk=(at,a)=>{if(at===row.input.length){assignments.push(a);return;}for(let x=row.input[at][0];x<=row.input[at][1];x++)walk(at+1,a.concat(x));};walk(0,[]);
  let count=0;const extrema=row.output.map(()=>[Infinity,-Infinity]);
  for(const a of assignments)for(let tail=0;tail<=1;tail++){
   const low=[row.u%2],high=Array(a.length+1);high[a.length]=tail;
   for(let i=0;i<a.length;i++)low[i+1]=Math.floor((a[i]+low[i])/10);
   for(let i=a.length-1;i>=0;i--)high[i]=Math.floor((a[i]+high[i+1])/10);
   const output=row.output.map((_,i)=>(a[i]+low[i])%10+(row.u%2===0?((i===0?0:a[i-1])+high[i])%10:(a[i]+high[i+1])%10));
   const ok=output.every((v,i)=>row.output[i][0]<=v&&v<=row.output[i][1]);
   output.forEach((v,i)=>{extrema[i][0]=Math.min(extrema[i][0],v);extrema[i][1]=Math.max(extrema[i][1],v);});
   if(!ok)failures.push({step:row.name,a,tail,low,high,output});count++;total++;
  }
  all.push({name:row.name,clock:row.u,input_ranges:row.input,output_ranges:row.output,checked_assignments:count,actual_extrema:extrema,status:failures.some(x=>x.step===row.name)?"FAIL":"PASS"});
 }
 const allowed=[[3,4,1],[3,10,4],[3,12,5],[5,6,1],[5,12,4],[5,14,5],[11,12,1],[13,14,1]],fibers=[];let tested=0;
 for(let v=3;v<=18;v++)for(let t=0;t<=1;t++)for(const d of[1,4,5,8]){
  tested++;const y=v%10+Math.floor((v+t)/10),m=(d+9*t+Math.floor(v/10))%10+(v+t)%10,a=(y+1)%10+y%10,b=2*m;
  if(!(y>=1&&y<=9&&m<=8&&[3,5,11,13].includes(a)))continue;
  const ok=y===v%9&&m===d+y&&a===2*y+1&&allowed.some(x=>x[0]===a&&x[1]===b&&x[2]===d);
  fibers.push({v,t,d,y,m,a,b,status:ok?"PASS":"FAIL"});if(!ok)failures.push({kind:"fiber",v,t,d,y,m,a,b});
 }
 return{schema:"e8-seven-prefix-bounded-equation-check-v1",status:failures.length?"FAIL":"PASS_BOUNDED_EQUATIONS_ONLY",row_checks:all,checked_row_assignments:total,fiber_domain_size:tested,fibers,failures,scope:"Necessary scalar bounds only. No physical realization, graph census, Lean compilation or accepted-proof replay."};
})
