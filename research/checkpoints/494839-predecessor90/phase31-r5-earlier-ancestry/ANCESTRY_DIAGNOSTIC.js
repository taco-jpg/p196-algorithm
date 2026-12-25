function runR5Ancestry(){
const rows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
const norm=(xs,c)=>{const digits=[];for(const x of xs){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};};
const cut=t=>Math.floor((t+3)/4);
const left=t=>rows[t%8];
const portLow=t=>{const r=left(t),c=norm([...r,...r],0).carry;return norm(r.slice(0,cut(t)%20),c).carry;};
const leftHigh=(t,j)=>{const r=left(t),v=[...r].reverse(),c=norm([...v,...v],0).carry;return norm(r.slice(j%20).reverse(),c).carry;};
const highDigit=(t,j)=>(left(t)[j%20]+leftHigh(t,j+1))%10;
const highVector=(q,e)=>{const h=Array(q.length+1);h[q.length]=e;for(let i=q.length-1;i>=0;i--)h[i]=Math.floor((q[i]+h[i+1])/10);return h;};
const key=r=>r.q.join(",")+"|"+r.e;
function predecessors(t,target,physical=true){
 const advance=t%4===0?1:0,clock=t%2===0?1:0;
 const wanted=advance?[left(t+1)[cut(t)%20],...target.q]:target.q;
 const targetH=highVector(target.q,target.e);
 let states=[{q:[],L:portLow(t),H:leftHigh(t,cut(t)),carries:[leftHigh(t,cut(t))]}];
 for(let i=0;i<wanted.length;i++){
  const next=[];
  for(const st of states)for(let q=0;q<=18;q++)for(let e=0;e<=1;e++){
   if(i===0&&q!==left(t)[cut(t)%20])continue;
   if(Math.floor((q+e)/10)!==st.H)continue;
   const out=(q+st.L)%10+(clock===0?(q+e)%10:(i===0?highDigit(t,cut(t)+19):(st.q[i-1]+st.H)%10));
   if(out!==wanted[i])continue;
   const L=Math.floor((q+st.L)/10);
   if(physical&&clock===1&&q===9){
    const targetCarry=targetH[i+1-advance];
    if(L===1&&e===0&&targetCarry===0)continue;
    if(L===0&&e===1&&targetCarry===1)continue;
   }
   next.push({q:[...st.q,q],L,H:e,carries:[...st.carries,e]});
  }
  states=next;
 }
 return states.map(s=>({q:s.q,e:s.H}));
}
let targets=[];
for(const A of [3,12])for(const B of [5,14])for(const C of [2,11])for(const D of [7,16])for(const e of [0,1])targets.push({q:[12,15,9,3,A,B,C,D],e});
const layer=[];
let histories=targets.map(q20=>({q20}));
for(let t=19;t>=16;t--){
 const next=[];
 for(const chain of histories)for(const prev of predecessors(t,chain["q"+(t+1)],true))next.push({...chain,["q"+t]:prev});
 histories=next;
 layer.push({phase:t,histories:histories.length,unique_sources:new Set(histories.map(h=>key(h["q"+t]))).size,phase20_profiles:[...new Set(histories.map(h=>key(h.q20)))].sort()});
}

const original16={target_count:targets.length,layer,histories};
const seed=histories.map(h=>({source:h.q16,label:h.q20.q.join(',')+'|'+h.q20.e}));
const labels=[...new Set(seed.map(s=>s.label))].sort();
let states=new Map();
for(const s of seed){const k=key(s.source),old=states.get(k)||{q:s.source.q,e:s.source.e,mask:0};old.mask|=1<<labels.indexOf(s.label);states.set(k,old);}
const layers=[];
for(let t=15;t>=9;t--){
 const next=new Map();
 for(const state of states.values())for(const p of predecessors(t,state,true)){const k=key(p);const old=next.get(k)||{...p,mask:0};old.mask|=state.mask;next.set(k,old);}
 states=next;
 const masks={};for(const s of states.values())masks[s.mask]=(masks[s.mask]||0)+1;
 layers.push({phase:t,source_length:states.values().next().value?.q.length||null,count:states.size,masks});
 if(states.size>100000)break;
}
return{schema:"p196-r5-shared-original-ancestry-diagnostic-v1",spec_blob:"de7351243e4138128234e625253cd72c0a45e6e8",original16,labels,layers,states:[...states.values()],qualification:"COMPUTATIONAL_RELAXATION_ONLY; no cap satisfiability converse or Lean adapter claimed"};
}
if(typeof module!=="undefined")module.exports={runR5Ancestry};
if(typeof require!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(runR5Ancestry())+"\n");
