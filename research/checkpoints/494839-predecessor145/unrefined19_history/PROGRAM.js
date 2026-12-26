function phase19InverseCarryQuery(inv,leftRows,newBad){
 const expect=(x,m)=>{if(!x)throw Error(m);},norm=(q,c)=>{const ds=[];for(const v of q){ds.push((v+c)%10);c=Math.floor((v+c)/10);}return{ds,c};},key=r=>[r.V,r.K,r.x,r.y].join(","),bad=new Set(newBad);
 const lr=leftRows[19%8],cut=Math.floor((19+3)/4),L0=norm(lr.slice(0,cut%20),norm(lr.concat(lr),0).c).c,H0=norm(lr.slice(cut%20).reverse(),norm(lr.slice().reverse().concat(lr.slice().reverse()),0).c).c;
 const table=[];for(let r=0;r<19;r++){const cells=[];for(let L=0;L<2;L++)for(let H=0;H<2;H++)for(let q=0;q<19;q++)for(let hn=0;hn<2;hn++)if(Math.floor((q+hn)/10)===H&&(q+L)%10+(q+hn)%10===r)cells.push({from:2*L+H,to:2*Math.floor((q+L)/10)+hn,q});table.push(cells);}
 const nodes=[{id:0,prefix:[],states:[{code:2*L0+H0,count:1,witness:[]}],edges:[]}],child=new Map();let rawChecks=0;
 function getNode(target){let id=0;for(let i=0;i<target.length;i++){const ck=id+"/"+target[i];let next=child.get(ck);if(next===undefined){
  const parent=nodes[id],states=new Map(),edges=[];for(const s of parent.states)for(const e of table[target[i]])if(e.from===s.code&&(i!==0||e.q===6)){const w=states.get(e.to);if(w)w.count+=s.count;else states.set(e.to,{code:e.to,count:s.count,witness:s.witness.concat([e.q])});edges.push({source:s.code,target:e.to,q:e.q});}
  next=nodes.length;nodes.push({id:next,parent:id,value:target[i],prefix:parent.prefix.concat([target[i]]),states:[...states.values()].sort((a,b)=>a.code-b.code),edges});child.set(ck,next);
 }id=next;}return nodes[id];}
 const retained=inv.preimages,contexts=[],modes={future:new Map(),predecessor:new Map(),three19:new Map(),four19:new Map()},rejects={no_predecessor:0,three:0,four:0},contextMap=new Map();
 for(let ri=0;ri<retained.length;ri++){const r=retained[ri],wits=r.witnesses.filter(w=>w.three_ok);if(!wits.length)continue;
  for(let ci=0;ci<r.phase20_contexts.length;ci++){const c=r.phase20_contexts[ci];if(!c.moving_compatible)continue;const ck=[c.E,c.X,c.Y,c.Z,c.c20].join(","),R=[12,15,9,3,3,14,2,16,15,c.E,c.X,c.Y,c.Z],node=getNode(R);if(!contextMap.has(ck)){
   for(const s of node.states){const low=norm(s.witness,L0),hi=norm(s.witness.slice().reverse(),s.code%2);expect(low.c===Math.floor(s.code/2)&&hi.c===H0&&low.ds.every((v,i)=>v+hi.ds[R.length-1-i]===R[i]),"exact19 inverse witness");rawChecks++;}contextMap.set(ck,node.id);
  }
  const choices=[];for(const s of node.states){const low19=Math.floor(s.code/2),high19=s.code%2,threeBad=c.Z===9&&low19!==high19&&c.l3===high19&&c.c20===high19&&c.c21===high19;if(threeBad)rejects.three++;
   for(const w of wits){const code=10*(128*low19+64*high19+32*c.l3+16*c.c20+8*r.low21+4*c.c21+2*r.low22+w.c22)+(c.Z+c.c20)%10,fourBad=bad.has(code);if(fourBad)rejects.four++;choices.push({state:s.code,future:w,three_ok:!threeBad,four_code:code,four_ok:!fourBad});}
  }
  if(!node.states.length)rejects.no_predecessor++;const rec={preimage:ri,context:ci,node:node.id,choices};contexts.push(rec);const witness={context_record:contexts.length-1};if(!modes.future.has(key(r)))modes.future.set(key(r),witness);
  if(node.states.length&&!modes.predecessor.has(key(r)))modes.predecessor.set(key(r),witness);
  if(choices.some(x=>x.three_ok)&&!modes.three19.has(key(r)))modes.three19.set(key(r),witness);
  if(choices.some(x=>x.three_ok&&x.four_ok)&&!modes.four19.has(key(r)))modes.four19.set(key(r),witness);
  }
 }
 const original=inv.modes.three.surviving_parameters;expect(modes.future.size===156&&original.every(p=>modes.future.has(key(p))),"same156 baseline");
 const out={};for(const[name,map]of Object.entries(modes)){const live=original.filter(p=>map.has(key(p)));out[name]={roots:live.length,triples:new Set(live.map(p=>[p.V,p.K,p.x].join(","))).size,surviving_parameters:live,excluded_parameters:original.filter(p=>!map.has(key(p))),witnesses:[...map.entries()].map(([parameter,witness])=>({parameter,witness}))};}
 return{schema:"P196.phase19-inverse-carry-query.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",inlets:{phase:19,cut,low:L0,high:H0,source_head:6},domain:"Unique phase20 thirteen-cell targets from retained compatible20→21→22 contexts; complete four-state stationary inverse, no old forward enumeration.",cell_table:table,prefix_trie:nodes,contexts,modes:out,counts:{prefix_trie_nodes:nodes.length,distinct20_targets:contextMap.size,context_records:contexts.length,inverse_witness_raw_checks:rawChecks,rejects},old_phase20_enumerations:0,saved_future_transition_calls:0,Lean_invocations:0};
}