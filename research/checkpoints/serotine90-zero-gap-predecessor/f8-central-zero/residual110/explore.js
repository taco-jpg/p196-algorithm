function deepAdvance(states,out,qGrow,extra=null,withEdges=false){
 const found=new Map(),edges=[];const bit=[0,1];
 for(const s of states){const [qprev,bprev,ql,qh,al,ah,bl,bh,pl,ph]=s;
  for(let x=0;x<=18;x++)for(const qn of bit){
   if(qh!==Math.floor((x+qn)/10))continue;
   const A=qGrow?(x+ql)%10+(qprev+qh)%10:(x+ql)%10+(x+qn)%10;
   for(const an of bit){if(ah!==Math.floor((A+an)/10))continue;
    const B=(A+al)%10+(A+an)%10;
    for(const bn of bit){if(bh!==Math.floor((B+bn)/10))continue;
     const P=(B+bl)%10+(bprev+bh)%10;
     if(extra&&((extra.p!==undefined&&P!==extra.p)||(extra.b!==undefined&&B!==extra.b)))continue;
     for(const pn of bit){if(ph!==Math.floor((P+pn)/10)||(P+pl)%10+(P+pn)%10!==out)continue;
      const n=[qGrow?x:0,B,Math.floor((x+ql)/10),qn,Math.floor((A+al)/10),an,Math.floor((B+bl)/10),bn,Math.floor((P+pl)/10),pn];
      found.set(n.join(","),n);if(withEdges)edges.push({from:s,to:n,x,A,B,P});
     }
    }
   }
  }
 }
 return {states:[...found.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}),edges};
}
function deepExplore(qGrow){
 let states=qGrow?[[15,13,1,0,0,1,1,0,0,1],[15,13,1,0,0,1,1,1,0,1],[15,13,1,1,0,1,1,0,0,1],[15,13,1,1,0,1,1,1,0,1]]:[[0,13,0,0,0,1,1,0,0,1],[0,13,0,0,0,1,1,1,0,1]];
 const prefix=[{cut:1,states}];
 for(let i=1;i<14;i++){states=deepAdvance(states,i===2?10:9,qGrow,i===1||i===3?{p:9}:null).states;prefix.push({cut:i+1,states});if(states.length>50000)throw Error("boundedstatebudget");}
 const initialStable=states;const seen=new Map([[JSON.stringify(states),14]]);let repeat=null;
 for(let i=14;i<60;i++){states=deepAdvance(states,9,qGrow).states;const key=JSON.stringify(states);prefix.push({cut:i+1,states});if(seen.has(key)){repeat={from:seen.get(key),to:i+1};break;}seen.set(key,i+1);if(states.length>50000)throw Error("boundedstatebudget");}
 let suffix=initialStable;const cuts=[];
 for(const out of [4,17,16,5,9,13]){suffix=deepAdvance(suffix,out,qGrow).states;cuts.push({out,states:suffix});}
 const step=deepAdvance(suffix,2,qGrow,null,true);
 const meeting=step.edges.filter(e=>{const s=e.from,n=e.to;
  if(n[8]!==n[9]||n[4]!==s[5]||n[5]!==s[4]||n[6]!==s[7]||n[7]!==s[6]||e.A%2||e.B%2)return false;
  return qGrow?(s[2]===s[3]&&e.x===s[0]):(n[2]===s[3]&&n[3]===s[2]&&e.x%2===0);
 });
 return{qGrow,prefix,repeat,suffix:cuts,centralAll:step.states,centralPhysicalNecessary:meeting};
}
function deepNGWitness(j,requireMod11){
 const initials=[[0,13,0,0,0,1,1,0,0,1],[0,13,0,0,0,1,1,1,0,1]];
 let map=new Map(initials.map(s=>[s.join(",")+";3",{state:s,r:3,path:[3]}]));const counts=[map.size],memo=new Map();
 for(let i=1;i<=j+6;i++){
  const out=i<j?(i===2?10:9):[4,17,16,5,9,13,2][i-j],next=new Map(),last=i===j+6;
  for(const v of map.values()){const key=v.state.join(",")+";"+out+";"+(i===1||i===3?"p9":"free");
   let edges=memo.get(key);if(!edges){edges=deepAdvance([v.state],out,false,i===1||i===3?{p:9}:null,true).edges;memo.set(key,edges);}
   for(const e of edges){const s=e.from,n=e.to;if(last&&(n[8]!==n[9]||n[4]!==s[5]||n[5]!==s[4]||n[6]!==s[7]||n[7]!==s[6]||n[2]!==s[3]||n[3]!==s[2]||e.x%2||e.A%2||e.B%2))continue;
    const r=((v.r+(i%2?-1:1)*(last?e.x/2:e.x))%11+11)%11;if(last&&requireMod11&&r!==0)continue;
    const k=n.join(",")+";"+r;if(!next.has(k))next.set(k,{state:n,r,path:[...v.path,e.x]});
   }
  }
  map=next;counts.push(map.size);
 }
 return{j,requireMod11,counts,witnesses:[...map.values()]};
}
function foldedStep(q){let c=0;const ds=[];for(const x of q){const v=x+c;ds.push(v%10);c=Math.floor(v/10);}const grow=c;if(grow)ds.push(c);const next=ds.map((d,i)=>d+ds[ds.length-1-i]);return{columns:next,grow,digits:ds};}
function physicalWitness(w){const half=w.path,q=[...half,...half.slice(0,-1).reverse()],a=foldedStep(q),b=foldedStep(a.columns),p=foldedStep(b.columns),out=foldedStep(p.columns);
 const d=Array(q.length).fill(0);for(let i=0;i<Math.floor(q.length/2);i++){d[i]=Math.floor(q[i]/2);d[q.length-1-i]=Math.ceil(q[i]/2);}d[Math.floor(q.length/2)]=q[Math.floor(q.length/2)]/2;
 const seed=BigInt(d.slice().reverse().join(""));function rev(n){return BigInt(n.toString().split("").reverse().join(""));}const orbit=[seed];for(let k=0;k<4;k++)orbit.push(orbit.at(-1)+rev(orbit.at(-1)));
 return{q,a:a.columns,b:b.columns,p:p.columns,out:out.columns,clocks:[a.grow,b.grow,p.grow,out.grow],widths:[q.length,a.columns.length,b.columns.length,p.columns.length,out.columns.length],seed:seed.toString(),orbit:orbit.map(x=>x.toString()),mod11:orbit.map(n=>Number(n%11n)),mod3:orbit.map(n=>Number(n%3n))};}

function exactControl(seed,steps=9){
 let n=BigInt(seed);const numbers=[],rows=[],clocks=[];
 for(let t=0;t<=steps;t++){const ds=n.toString().split("").reverse().map(Number);numbers.push(n.toString());rows.push(ds.map((x,i)=>x+ds[ds.length-1-i]));if(t<steps){const m=n+BigInt(n.toString().split("").reverse().join(""));clocks.push(m.toString().length-ds.length);n=m;}}
 return {seed,numbers,rows,clocks};
}
const result={status:"COMPUTATIONAL_EVIDENCE_LEAN_PENDING",exploration:[deepExplore(false),deepExplore(true)],witnesses:[17,20].map(j=>{const r=deepNGWitness(j,true);return{...r,physical:r.witnesses.map(physicalWitness)};}),control:exactControl("23411255596686692036571407463029557559444211331")};
console.log(JSON.stringify(result,(k,v)=>typeof v==="bigint"?v.toString():v,2));
