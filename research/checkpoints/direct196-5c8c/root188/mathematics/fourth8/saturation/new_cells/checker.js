return function verifyNewCells() {
  const profiles=[],extended=[],failures=[];
  for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)
  for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++)
  for(let f=0;f<2;f++)for(let a=0;a<2;a++){
    if(a!==Math.floor((x+1)/10)||c!==Math.floor((x+d)/10)||d!==Math.floor((y+f)/10))continue;
    if(5+9*b!==(x+1)%10+(15+c)%10||18!==(y+a)%10+(x+d)%10)continue;
    const p={x,y,b,c,d,f,a}; profiles.push(p);
    if(!(x===9-b&&y===8+b&&c===0&&d===b&&a===1-b&&(b!==1||f===1)))failures.push({type:"saturation",p});
    for(let z=0;z<=18;z++)for(let g=0;g<2;g++){
      if(f!==Math.floor((z+g)/10))continue;
      const sixth=z%10+(y+f)%10, q={...p,z,g,sixth};
      extended.push(q);
      if((b===0&&sixth<8)||(b===1&&sixth>9))failures.push({type:"sixth",q});
    }
  }
  return {schema:"p196-fourth8-fifth18-new-saturation-cells-v1",
    status:failures.length?"COUNTEREXAMPLE":"PASS_LOCAL_EQUATIONS_ONLY",
    scope:"Only the new fourth/fifth saturation and reflected sixth equations. No orbit, old inverse frontier, provider proof, or occurrence computation.",
    profiles,profile_count:profiles.length,extended,extended_count:extended.length,
    failures,failed:failures.length,
    neutral_z9:extended.filter(p=>p.z===9),
    bounds_by_b:[0,1].map(b=>{const a=extended.filter(p=>p.b===b).map(p=>p.sixth);return {b,min:Math.min(...a),max:Math.max(...a)};}),
    native_actions:0,old_frontier_or_provider_rerun:false};
};