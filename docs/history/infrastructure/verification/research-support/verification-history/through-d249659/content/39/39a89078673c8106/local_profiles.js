function predecessorProfiles(target) {
 const carry=(x,c)=>Math.floor((x+c)/10), digit=(x,c)=>(x+c)%10;
 const out=[];
 for(const mode of [0,1]) {
  function walk(i,source,low,upper) {
   if(i===target.length){out.push({mode:mode===0?"NG":"G",source,low,upper});return;}
   for(let x=i===0?1:0;x<=18;x++)for(let nextUpper=0;nextUpper<=1;nextUpper++){
    if(carry(x,nextUpper)!==upper[i])continue;
    let emitted;
    if(mode===0)emitted=digit(x,low[i])+digit(x,nextUpper);
    else if(i===0)emitted=1+digit(x,0);
    else emitted=digit(x,low[i])+digit(source[i-1],upper[i]);
    if(emitted!==target[i])continue;
    walk(i+1,[...source,x],[...low,carry(x,low[i])],[...upper,nextUpper]);
   }
  }
  walk(0,[],[0],[mode]);
 }
 return {target,rows:out,unique_sources:[...new Map(out.map(x=>[x.mode+":"+x.source.join(","),{mode:x.mode,source:x.source}])).values()]};
}
return {schema:"p196.original-column-predecessor-diagnostic.v1",status:"COMPUTATIONAL_LOCAL_SUPERSET_ONLY",results:I.targets.map(predecessorProfiles),scope:{first_coefficient:"1..18",other_coefficients:"0..18",low_initial:0,upper_initial:"mode0 or1",reflected_bits:"0 or1",growing_low1_forced_to_one:false,palindromic_width_coincidences_imposed:false,actual_orbit_occurrence_proved:false},native_actions:0};
