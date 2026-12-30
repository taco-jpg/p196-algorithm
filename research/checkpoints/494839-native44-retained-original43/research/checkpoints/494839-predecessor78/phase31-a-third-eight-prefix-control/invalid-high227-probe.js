function probeR6Eight(leftRows, depth) {
 const norm=(v,c)=>{const a=[];for(const x of v){a.push((x+c)%10);c=Math.floor((x+c)/10);}return [a,c];};
 const left=t=>leftRows[t%8], cut=t=>Math.floor((t+3)/4);
 const low=t=>{const r=left(t),c=norm([...r,...r],0)[1];return norm(r.slice(0,cut(t)%20),c)[1];};
 const high=(t,j)=>{const r=left(t),rr=[...r].reverse(),c=norm([...rr,...rr],0)[1];return norm(r.slice(j%20).reverse(),c)[1];};
 const leftdigit=(t,j)=>(left(t)[j%20]+high(t,j+1))%10;
 const H=(q,k,c)=>norm(q.slice(k).reverse(),c)[1];
 const prefix=(q,p)=>p.every((x,i)=>q[i]===x);
 const required={21:[9,5,13,6,8,7,10,8],22:[18,11,6,13,16,15,0,17],23:[16,11,8,10,11,13,6,8],24:[14,3,18,1,4,7,13,17],25:[8,12,10,5,11,11,12],26:[17,5,1,12,3,4],27:[14,13,6,4,6,7],29:[17,11,12,11,9],30:[15,4,6,3,9],31:[8,10,10,9,13]};
 const fixedHigh={21:[[7,0],[8,0]],22:[[7,0]],23:[[7,0],[8,1]],24:[[6,1]],25:[[6,1]],26:[[6,0]],27:[[6,1]],29:[[5,0]],30:[[5,1]],31:[[5,0]]};
 let states=new Map();
 for(const q of [3,12])for(const r of [5,14])for(const s of [2,11])for(const x of [8,17])for(const z of [0,9]) {
  const start=[12,15,9,3,q,r,s,x,z];
  const expand=(v)=>{if(v.length===depth){states.set(v.join(","),{q:v,path:[]});return;}for(let u=0;u<=18;u++)expand([...v,u]);};
  expand(start);
 }
 const counts=[{t:20,n:states.size}],layers=[];
 for(let t=20;t<=52;t++){
  const next=new Map(), valid=[];
  for(const state of states.values())for(let c=0;c<=1;c++){
   const q=state.q;if(H(q,0,c)!==high(t,cut(t)))continue;if(required[t]&&!prefix(q,required[t]))continue;
   if(t===20&&q[8]===9&&(q[7]!==17||H(q,9,c)!==1))continue;
   if(t===29&&q[5]===5&&H(q,6,c)!==1)continue;
   if(t===28&&q[5]!==15)continue;
   if((fixedHigh[t]||[]).some(([k,v])=>H(q,k,c)!==v))continue;
   const a=norm(q,low(t))[0],h=norm([...q].reverse(),c)[0].reverse();
   const cells=q.map((_,i)=>a[i]+(t%2===1?h[i]:i===0?leftdigit(t,cut(t)+19):h[i-1]));
   if(t%4===0&&cells[0]!==left(t+1)[cut(t)%20])continue;
   const out=t%4===0?cells.slice(1):cells;
   if((t+1)%80===45 ? ![4,9].includes(out[0]) : out[0]!==left(t+1)[cut(t+1)%20])continue;
   const witness={q:out,path:[...state.path,{t,q,c,out}]};next.set(out.join(","),witness);valid.push({q,c,out});
  }
  layers.push({t,source_states:states.size,valid_edges:valid.length,distinct_outputs:next.size,valid});
  states=next;counts.push({t:t+1,n:states.size});if(!states.size)break;
 }
 return {counts,layers,witnesses:[...states.values()]};
}

const leftRows = [[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
const result = probeR6Eight(leftRows, 10);
