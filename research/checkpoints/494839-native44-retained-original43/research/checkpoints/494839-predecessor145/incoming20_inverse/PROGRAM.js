function invertPhase20RetainingMiddleCarry(coupling,oldImage){
 const expect=(x,m)=>{if(!x)throw Error(m);},key=r=>[r.V,r.K,r.x,r.y].join(","),source=coupling.all_relevant_preimages,results=[];let inverseContexts=0,compatibleContexts=0,oldWitnessChecks=0;
 const old=new Map(oldImage.image.map(x=>[x.parameter.join(","),x.witness])),base=new Map(),three=new Map(),four=new Map(),contextKeys=new Set();
 for(const r of source){
  const contexts=[];
  for(const E of [6,15])for(let h1=0;h1<2;h1++)for(let X=0;X<19;X++){
   const l0=Math.floor(E/10),h0=Math.floor((X+h1)/10),l1=Math.floor((X+l0)/10);if((X+l0)%10+(E+h0)%10!==r.V)continue;
   const ry=r.a-(X+h1)%10;if(ry<0||ry>9)continue;
   for(let uy=0;uy<3;uy++){const Y=10*uy+ry-l1;if(Y<0||Y>18)continue;
    for(let h2=0;h2<2;h2++){if(Math.floor((Y+h2)/10)!==h1)continue;const l2=Math.floor((Y+l1)/10),rz=r.d-(Y+h2)%10;if(rz<0||rz>9)continue;
     for(let uz=0;uz<3;uz++){const Z=10*uz+rz-l2;if(Z<0||Z>18)continue;
      for(let c20=0;c20<2;c20++){if(Math.floor((Z+c20)/10)!==h2)continue;
       const l3=Math.floor((Z+l2)/10),H=Math.floor((r.d+r.c21)/10),K=Math.floor((r.a+H)/10),ell=Math.floor((r.V+1)/10),x=(r.a+ell)%10+(r.a+H)%10,y=(r.d+Math.floor((r.a+ell)/10))%10+(r.d+r.c21)%10;
       expect(K===r.K&&x===r.x&&y===r.y,"same two-edge output");const rejected=[X===9&&l1!==h1&&K===h1,Y===9&&l2!==h2&&H===h2,Z===9&&l3!==c20&&r.c21===c20];
       const c={E,X,Y,Z,c20,c21:r.c21,h0,h1,h2,l0,l1,l2,l3,V:r.V,a:r.a,d:r.d,H,K,x,y,moving_compatible:!rejected.some(Boolean),rejected_moving_nine:rejected};
       const ck=[E,X,Y,Z,c20,r.c21].join(",");expect(!contextKeys.has(ck),"unique recovered context");contextKeys.add(ck);contexts.push(c);inverseContexts++;if(c.moving_compatible)compatibleContexts++;
      }
     }
    }
   }
  }
  const prior=old.get(key(r));if(prior&&prior.a===r.a&&prior.d===r.d&&prior.c21===r.c21){expect(contexts.some(c=>["E","X","Y","Z","c20","c21"].every(k=>c[k]===prior[k])&&c.moving_compatible),"retained old witness recovered");oldWitnessChecks++;}
  const live=contexts.filter(c=>c.moving_compatible);const witnesses=r.witnesses,rec={...r,phase20_contexts:contexts,compatible_context_count:live.length};results.push(rec);
  if(live.length){if(witnesses.length&&!base.has(key(r)))base.set(key(r),{preimage:results.length-1,context:contexts.findIndex(c=>c.moving_compatible),future:witnesses[0]});
   const w3=witnesses.find(w=>w.three_ok);if(w3&&!three.has(key(r)))three.set(key(r),{preimage:results.length-1,context:contexts.findIndex(c=>c.moving_compatible),future:w3});
   const w4=witnesses.find(w=>w.three_ok&&w.four_ok&&w.future_four_ok);if(w4&&!four.has(key(r)))four.set(key(r),{preimage:results.length-1,context:contexts.findIndex(c=>c.moving_compatible),future:w4});
  }
 }
 const original=coupling.modes.baseline.surviving_parameters;expect(base.size===157&&original.every(p=>base.has(key(p))),"recover original157");
 const modes={};for(const[name,map]of Object.entries({baseline:base,three,four})){const live=original.filter(p=>map.has(key(p)));modes[name]={count:live.length,triples:new Set(live.map(p=>[p.V,p.K,p.x].join(","))).size,surviving_parameters:live,excluded_parameters:original.filter(p=>!map.has(key(p))),witnesses:[...map.entries()].map(([parameter,witness])=>({parameter,witness}))};}
 return{schema:"P196.phase20-inverse-with21-carry.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",scope:"Target-driven exact inverse of existing moving two-edge coordinate formulas for all182 retained phase21 preimages, with c21 preserved; not a rerun of original54872 forward enumeration.",counts:{preimages:source.length,inverse_contexts:inverseContexts,moving_compatible_contexts:compatibleContexts,retained_old_witnesses_checked:oldWitnessChecks},modes,preimages:results,full_forward_enumerations:0,transition_model_calls:0,Lean_invocations:0};
}