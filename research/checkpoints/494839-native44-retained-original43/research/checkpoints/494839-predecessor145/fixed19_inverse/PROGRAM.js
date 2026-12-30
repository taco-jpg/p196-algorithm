function fixedPhase19TailInverse(inv,leftRows,newBad){
 const expect=(x,m)=>{if(!x)throw Error(m);},key=r=>[r.V,r.K,r.x,r.y].join(","),bad=new Set(newBad),norm=(q,c)=>{const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return{d,c};};
 const lr=leftRows[3],L0=norm(lr.slice(0,5),norm(lr.concat(lr),0).c).c,H0=norm(lr.slice(5).reverse(),norm(lr.slice().reverse().concat(lr.slice().reverse()),0).c).c;
 const fixed=[6,7,9,11,11,6,11,7,17],targets=[],targetMap=new Map(),records=[],modes={baseline:new Map(),fixed19:new Map(),three19:new Map(),four19:new Map()};let fullChecks=0,threeRejected=0,fourRejected=0;
 function inverse(c){const k=[c.E,c.X,c.Y,c.Z].join(",");if(targetMap.has(k))return targetMap.get(k);const states=[],h10=c.E===6?1:0,tenth=c.E===6?12:17;
  for(let u=0;u<19;u++)for(let h11=0;h11<2;h11++){if(Math.floor((u+h11)/10)!==h10||(u+1)%10+(u+h11)%10!==c.X)continue;const l11=Math.floor((u+1)/10);
   for(let v=0;v<19;v++)for(let h12=0;h12<2;h12++){if(Math.floor((v+h12)/10)!==h11||(v+l11)%10+(v+h12)%10!==c.Y)continue;const l12=Math.floor((v+l11)/10);
    for(let w=0;w<19;w++)for(let c19=0;c19<2;c19++){if(Math.floor((w+c19)/10)!==h12||(w+l12)%10+(w+c19)%10!==c.Z)continue;
     const low19=Math.floor((w+l12)/10),Q=fixed.concat([tenth,u,v,w]),R=[12,15,9,3,3,14,2,16,15,c.E,c.X,c.Y,c.Z],lo=norm(Q,L0),hi=norm(Q.slice().reverse(),c19);
     expect(lo.c===low19&&hi.c===H0&&lo.d.every((x,i)=>x+hi.d[12-i]===R[i]),"full new fixed19 witness");fullChecks++;states.push([u,v,w,c19,low19,h11,h12,l11,l12]);
    }
   }
  }
  const id=targets.length;targets.push({id,E:c.E,X:c.X,Y:c.Y,Z:c.Z,states});targetMap.set(k,id);return id;
 }
 for(let ri=0;ri<inv.preimages.length;ri++){const r=inv.preimages[ri],wf=r.witnesses.flatMap((w,i)=>w.three_ok?[i]:[]);if(!wf.length)continue;
  for(let ci=0;ci<r.phase20_contexts.length;ci++){const c=r.phase20_contexts[ci];if(!c.moving_compatible)continue;const target=inverse(c),states=targets[target].states,choices=[];
   states.forEach((st,si)=>{const high19=st[3],low19=st[4],threeBad=c.Z===9&&low19!==high19&&c.l3===high19&&c.c20===high19&&c.c21===high19;if(threeBad)threeRejected++;
    for(const wi of wf){const w=r.witnesses[wi],code=10*(128*low19+64*high19+32*c.l3+16*c.c20+8*r.low21+4*c.c21+2*r.low22+w.c22)+(c.Z+c.c20)%10,fourBad=bad.has(code);if(fourBad)fourRejected++;choices.push([si,wi,threeBad?0:1,fourBad?0:1,code]);}
   });
   const rec={preimage:ri,context:ci,target,choices};records.push(rec);const k=key(r),wit={record:records.length-1};if(!modes.baseline.has(k))modes.baseline.set(k,wit);
   if(states.length&&!modes.fixed19.has(k))modes.fixed19.set(k,wit);if(choices.some(x=>x[2])&&!modes.three19.has(k))modes.three19.set(k,wit);if(choices.some(x=>x[2]&&x[3])&&!modes.four19.has(k))modes.four19.set(k,wit);
  }
 }
 const original=inv.modes.three.surviving_parameters;expect(modes.baseline.size===156,"baseline156");const out={};for(const[n,m]of Object.entries(modes)){const live=original.filter(p=>m.has(key(p)));out[n]={roots:live.length,triples:new Set(live.map(p=>[p.V,p.K,p.x].join(","))).size,surviving_parameters:live,excluded_parameters:original.filter(p=>!m.has(key(p))),witnesses:[...m.entries()].map(([parameter,witness])=>({parameter,witness}))};}
 return{schema:"P196.fixed-phase19-tail-inverse.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",fixed19_prefix9:fixed,initial19:{low:L0,high:H0},tenth_by_E:{6:[12,1,1],15:[17,0,1]},state_fields:["u","v","w","c19","low19","h11","h12","l11","l12"],choice_fields:["inverse_state","future_witness_index","three_ok","four_ok","four_code"],targets,records,modes:out,counts:{unique_targets:targets.length,new_inverse_witness_checks:fullChecks,context_records:records.length,threeRejected,fourRejected},prior_inverse_replays:0,prior_forward_model_calls:0,Lean_invocations:0};
}