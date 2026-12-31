function construct(spec){
 const names=["a","r","u","v","q","h","p","g","R","S"],mode=[1,0,0,0,1,0,0,1,0],cap=spec.limits.max_states_per_cut;
 const pre=spec.retained_prefix,trace=[];
 let states=[{lo:Array(9).fill(0),back:mode.slice(),prev:Array(9).fill(0),prevBack:Array(9).fill(0),path:[]}];
 function expand(st,i,a){
  const out=[];
  function stage(k,value,vals,lo,bk){
   if(value<0||value>18)return;
   const name=names[k];
   if(pre[name]&&i<pre[name].length&&value!==pre[name][i])return;
   if(name==="g"&&i>=8&&value>9)return;
   if(k===9){if(value>9)return;out.push({lo,back:bk,prev:vals,prevBack:st.back,path:st.path.concat(a)});return;}
   const low=Math.floor((value+st.lo[k])/10);
   for(let b=0;b<=1;b++){
    if(Math.floor((value+b)/10)!==st.back[k])continue;
    if(name==="R"){
     const guard=value===9?st.lo[k]+b>=1:2*(value%10)+st.lo[k]+b<=9;
     if(!guard)continue;
    }
    const next=mode[k]?(i===0?value+1-10*low:value+st.prev[k]+st.lo[k]+st.back[k]-10*(low+st.prevBack[k])):2*value+st.lo[k]+b-10*(low+st.back[k]);
    stage(k+1,next,vals.concat(value),lo.concat(low),bk.concat(b));
   }
  }
  stage(0,a,[],[],[]);
  return out;
 }

 const seen=Array.from({length:spec.limits.half_columns+1},()=>new Set());
 let nodes=0,leaves=0,capHit=false,firstRejected=null,solution=null;
 function physical(path){
  const rows={a:path.concat([...path].reverse())},steps={};
  function calc(q){const c=[0],d=[];for(let i=0;i<q.length;i++){d.push((q[i]+c[i])%10);c.push(Math.floor((q[i]+c[i])/10));}const out=c[q.length];if(out)d.push(out);return{carry:c,out,next:d.map((x,i)=>x+d[d.length-1-i])};}
  for(let k=0;k<9;k++){steps[names[k]]=calc(rows[names[k]]);rows[names[k+1]]=steps[names[k]].next;}
  const P=rows.g.length,W=rows.q.length,cg=steps.g.carry,cR=steps.R.carry,R=rows.R;
  const tests={
   widths:names.every(n=>rows[n].length===spec.width[n]),
   modes:names.slice(0,9).every((n,k)=>steps[n].out===mode[k]),
   prefixes:Object.entries(pre).every(([n,p])=>p.every((x,i)=>rows[n][i]===x)),
   admissible:names.every(n=>rows[n][0]>0&&rows[n].every((x,i)=>x<=18&&x>=0&&x===rows[n][rows[n].length-1-i]&&(2*i!==rows[n].length-1||x%2===0))),
   terminal_return:cg[W]===0&&cg[W+1]===1&&rows.g[W]>=10&&Array.from({length:W-8},(_,k)=>8+k).every(i=>cg[i+1]===0),
   nine_band:Array.from({length:5},(_,k)=>3+k).every(i=>rows.g[i]===9&&R[i]===9&&cg[i+1]===1&&cg[P-1-i]===0&&cR[i+1]===0&&cR[P-i]===1),
   whole_guard:R.every((x,i)=>x===9?cR[i]+cR[P-i]>=1:2*(x%10)+cR[i]+cR[P-i]<=9),
   final_low:rows.S.every(x=>x<=9)
  };
  return{rows,steps,tests,pass:Object.values(tests).every(Boolean)};
 }
 function dfs(st,i){
  nodes++;
  const key=[st.lo,st.back,[st.prev[0],st.prev[4],st.prev[7]],[st.prevBack[0],st.prevBack[4],st.prevBack[7]]].map(x=>x.join(",")).join("|");
  if(seen[i].has(key))return false;
  seen[i].add(key);if(seen[i].size>cap){capHit=true;return false;}
  if(i===spec.limits.half_columns){
   leaves++;if(st.lo[0]!==st.back[0])return false;
   const p=physical(st.path);if(p.pass){solution={path:st.path,terminal_state:st,physical:p};return true;}
   if(!firstRejected)firstRejected={path:st.path,tests:p.tests};
   return false;
  }
  const options=i<pre.a.length?[pre.a[i]]:i===8?[2,3]:Array.from({length:19},(_,j)=>j);
  for(const a of options)for(const nxt of expand(st,i,a)){
   if(dfs(nxt,i+1))return true;
   if(capHit)return false;
  }
  return false;
 }
 dfs(states[0],0);
 return{status:solution?"COMPLETE_PHYSICAL_CONTROL_FOUND":capHit?"STATE_CAP_INCONCLUSIVE":"NO_CONSTRUCTION_FOR_THIS_EXACT_SEED_WIDTH",nodes,leaves,seen_counts:seen.map(x=>x.size),firstRejected,solution};
}