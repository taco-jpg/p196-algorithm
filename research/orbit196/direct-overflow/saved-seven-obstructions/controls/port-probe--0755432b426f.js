return function(witness,bridge) {
 const low=w=>{const a=[0];for(const x of w)a.push(Math.floor((x+a.at(-1))/10));return a;};
 const states=[];for(let x=0;x<=18;x++)for(let h=0;h<2;h++)if([0,1].some(k=>Math.floor((x+k)/10)===h))states.push({x,h});
 const key=s=>s.x*2+s.h;
 function predecessorStates(source,target,current) {
  const g=source[0]===9 ? (target[0]===10?1:target[0]===18?0:-1) : source[0]>=10?1:0;
  if(g<0)throw Error("outer9 target does not select a mode");
  const l=low(source),out=new Map();
  for(const s of states)for(let k=0;k<2;k++) {
   if(Math.floor((s.x+k)/10)!==s.h)continue;
   const last6=g ? (source[6]+l[6])%10+(source[5]+Math.floor((source[6]+s.h)/10))%10 :
                    (source[6]+l[6])%10+(source[6]+s.h)%10;
   if(last6!==target[6])continue;
   const y=g ? (s.x+l[7])%10+(source[6]+s.h)%10 :
               (s.x+l[7])%10+(s.x+k)%10;
   const targets=current.filter(t=>t.x===y);
   if(targets.length)out.set(key(s),{...s,k,targetKeys:targets.map(key)});
  }
  return [...out.values()];
 }
 function propagate(rows,initial) {
  let current=initial.map(x=>({...x}));const layers=[current];
  for(let i=1;i<rows.length;i++){current=predecessorStates(rows[i],rows[i-1],current);layers.push(current);}
  return layers;
 }

 const current=[5,9,10,15,9,9,9],parent=[2,14,14,17,9,9,9];
 const rows=[current,parent,...bridge.entry],layers=propagate(rows,states),cycle=witness.cycle;
 const end=layers.at(-1).map(({x,h})=>({x,h}));
 const laps=[];let live=end;
 for(let i=0;i<8;i++){const ll=propagate(cycle,live);live=ll.at(-1).map(({x,h})=>({x,h}));laps.push({lap:i+1,states:live,minLayer:Math.min(...ll.map(x=>x.length))});}
 const plain=propagate(bridge.entry,states),cyclePlain=propagate(cycle,states);
 const relation=states.map(s=>({from:s,to:propagate(cycle,[s]).at(-1).map(({x,h})=>({x,h}))}));
 return {schema:"P196_SAVED_CYCLE_EIGHTH_PORT_PROBE_V1",status:"COMPUTATIONAL_NECESSARY_CONSTRAINT_PROBE_NOT_LEAN_VERIFIED",qualification:"Only original fixed path/cycle words are used. Last known cell and new eighth-cell carry equations are checked, not an inverse enumeration. State x is eighth coefficient; h/k are actual reflected cuts7/8. No actual196 realization or global closure is inferred.",word_edge_count:rows.length-1,cycle_edges:cycle.length-1,root:bridge.entry[0],layers:layers.map((s,i)=>({index:i,word:rows[i],states:s.map(({x,h,k})=>({x,h,k}))})),plain_root_first_empty:plain.findIndex(x=>!x.length),plain_root_layers:plain.map((s,i)=>({index:i,word:bridge.entry[i],states:s.map(({x,h,k})=>({x,h,k}))})),cycle_first_empty:cyclePlain.findIndex(x=>!x.length),cycle_initial_layers:cyclePlain.slice(0,1+cyclePlain.findIndex(x=>!x.length)).map((s,i)=>({index:i,word:cycle[i],states:s.map(({x,h,k})=>({x,h,k}))})),end_states:end,lap_summaries:laps,cycle_relation:relation,first_empty_layer:layers.findIndex(x=>!x.length),inverse_evaluations:0,original_invariant_evaluations:0};
};
