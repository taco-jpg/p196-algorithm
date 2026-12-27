return function analyzeSeventh(){
 const ng=[];for(let w=0;w<=18;w++)for(let wb=0;wb<=1;wb++){
  if(Math.floor((w+wb)/10)!==0)continue;
  const wl=Math.floor((w+1)/10),v=(w+1)%10+(w+wb)%10;
  for(let vb=0;vb<=1;vb++){if(Math.floor((v+vb)/10)!==0)continue;
   const vl=Math.floor(v/10),s=v%10+(v+vb)%10;
   for(let sb=0;sb<=1;sb++){if(Math.floor((s+sb)/10)!==0)continue;
    ng.push({w,v,s,low7:[wl,vl,Math.floor((s+1)/10)],back7:[wb,vb,sb]});
   }
  }
 }
 const growing=[];for(const kind of ["eighteen","four_nine"])for(let x4=0;x4<=18;x4++){
  if(kind==="four_nine"&&x4!==4)continue;const x5=kind==="eighteen"?18:9;
  for(let l4=0;l4<=1;l4++)for(let b5=0;b5<=1;b5++)for(let b6=0;b6<=1;b6++){
   if(Math.floor((x5+b6)/10)!==b5)continue;
   const l5=Math.floor((x4+l4)/10),l6=Math.floor((x5+l5)/10),w5=(x5+l5)%10+(x4+b5)%10;
   if(w5!==13)continue;
   for(let x6=0;x6<=18;x6++)for(let b7=0;b7<=1;b7++){
    if(Math.floor((x6+b7)/10)!==b6)continue;
    growing.push({kind,x4,x5,x6,low:[l4,l5,l6,Math.floor((x6+l6)/10)],back:[Math.floor((x4+b5)/10),b5,b6,b7],w5,w6:(x6+l6)%10+(x5+b6)%10});
   }
  }
 }
 return{schema:"p196-third-seventh-exact-local-equations-v1",nongrowing_states:ng,growing_states:growing,nongrowing_W6_values:[...new Set(ng.map(r=>r.w))],maximum_nongrowing_W6:Math.max(...ng.map(r=>r.w)),minimum_growing_W6:Math.min(...growing.map(r=>r.w6)),minimum_four_nine_W6:Math.min(...growing.filter(r=>r.kind==="four_nine").map(r=>r.w6)),intersection:ng.filter(n=>growing.some(g=>n.w===g.w6)).length,qualification:"Supplemental local arithmetic only; the Lean source consumes exact Foundation equations and omega, not this table."};
};