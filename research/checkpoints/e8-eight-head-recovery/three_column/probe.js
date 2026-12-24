"use strict";
function calculateThreeColumnProjection(){
  const even=[0,16,5,8,3,11,14,9],odd=[10,7,12,13,11,5,7,4];
  const lo=[[1,0,1,0,0,0,1,1],[0,1,0,1,1,1,0,0]];
  const hi=[[0,1,0,0,0,1,1,0],[1,0,1,1,1,0,0,0]];
  const phase=t=>t%304,shift=t=>Math.floor(10*phase(t)/76)%8;
  function word(t){const a=phase(t)%2===0?even:odd,r=shift(t);return a.slice(r).concat(a.slice(0,r));}
  function digits(a,c){const out=[];for(const x of a){out.push((x+c)%10);c=Math.floor((x+c)/10);}return out;}
  function frame(t){
    const p=phase(t)%2,s=shift(t),w=word(t),n=word((t+1)%304);
    const high=digits(w.slice().reverse(),hi[p][s]).reverse();
    const movement=(shift((t+1)%304)+8-s)%8;
    if(movement>1)throw Error("invalid selected movement");
    return {lowIn:lo[p][s],highLeft:p===0?[high[7]]:[],targetLeft:movement?[n[7]]:[]};
  }
  function prefix(t,q,b){
    const f=frame(t),p=word(t).concat(q),low=digits(p,f.lowIn);
    const high=f.highLeft.concat(digits(p.slice().reverse(),b).reverse());
    return low.map((x,i)=>x+high[i]);
  }
  function equal(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
  // Calibration uses one published eight-edge literal certificate, never a prior census.
  const oldHead=[15,6,14,5,12,3,7,7,2],oldSecond=[6,12,4,9,9,2,4,11,0],oldInlet=[0,0,0,1,0,0,0,0];
  for(let i=0;i<8;i++){
    const t=8+i,expect=frame(t).targetLeft.concat(word(t+1),[oldHead[i+1],oldSecond[i+1]]).slice(0,10);
    if(!equal(prefix(t,[oldHead[i],oldSecond[i]],oldInlet[i]),expect))throw Error("literal calibration "+i);
  }
  const encode=q=>(q[0]*19+q[1])*19+q[2];
  const decode=k=>[Math.floor(k/361),Math.floor(k/19)%19,k%19];
  const maps=new Array(8),counts=new Array(8),edgeCounts=new Array(8),layers=[];
  for(let i=7;i>=0;i--){
    const t=8+i,f=frame(t),fixed=f.targetLeft.concat(word(t+1)),good=new Map();
    let edges=0;
    for(let k=0;k<6859;k++){
      const q=decode(k);
      for(let b=0;b<2;b++){
        const raw=prefix(t,q,b);
        if(!equal(raw.slice(0,fixed.length),fixed))continue;
        const tail=raw.slice(fixed.length);
        if(tail.some(x=>x<0||x>=19))throw Error("target coefficient bound");
        let next;
        if(i===7){if(tail.length!==2)throw Error("final crop arity");next=tail.concat([0]);}
        else {if(tail.length!==3)throw Error("uncropped arity");next=tail;if(!maps[i+1].has(encode(next)))continue;}
        edges++;
        if(!good.has(k))good.set(k,{b,next});
      }
    }
    maps[i]=good;counts[i]=good.size;edgeCounts[i]=edges;
    layers[i]=Array.from(good,([state,e])=>({state,inlet:e.b,next:encode(e.next)}));
  }
  const witnesses=[];
  for(let h=0;h<19;h++){
    const k0=Array.from(maps[0].keys()).find(k=>Math.floor(k/361)===h);
    if(k0===undefined)continue;
    const rows=[],inlets=[];let k=k0;
    for(let i=0;i<8;i++){rows.push(decode(k));const e=maps[i].get(k);inlets.push(e.b);k=encode(e.next);}
    rows.push(decode(k));
    witnesses.push({head:h,rows,inlets});
  }
  return {schema:1,status:"COMPUTED_ONLY_NEW_THREE_COLUMN_PROJECTION",phases:[8,9,10,11,12,13,14,15],
    source_state_domain:"Fin19 cubed",deeper_inlet_domain:"Fin2",prefix_length:11,
    final_observed_target_coefficients:2,final_third_placeholder_unconstrained:true,
    source_inputs:{frontier_zero_cycle:"44b87037cca2957f9d3d6b08bbeec4e7e9d0e6788286b125358794ba104f0424",
      eight_bulk_rotation:"a8da7b3a81ad22cc3192a34be3062fe664f06ac54ce4046577f1aa7b003d70ce",
      renewal_prefix_barrier:"30d155a1c090b854de3da1407878a23ad64e5252abcf6d00e508cc7bb0e75ccc",
      periodic_core:"bb347441cc0cb0b1da3cd1eb2bb14dafc20d2b03a726da10f7c73c51eccaf890"},
    calibration:"Eight equations of the already published positive15 two-column literal; no old census",
    viable_source_state_counts:counts,viable_edge_counts:edgeCounts,initial_heads:witnesses.map(x=>x.head),
    witnesses,layers,physical_cap_claim:false,shared_deeper_suffix_claim:false,temporal_return_claim:false,
    scope:"Seven uncropped eleven-cell edges and the genuine final crop; each third cell is shared between adjacent rows. Only the deeper reverse inlet remains independent."
  };
}
return calculateThreeColumnProjection();
