function evidence() {
  const all=[];
  for(let c=0;c<2;c++)for(let g=0;g<2;g++)for(let E=0;E<19;E++)for(let h=0;h<2;h++){
    if(Math.floor((E+h)/10)!==g)continue;
    const Z=(E+c)%10+(7+9*c+g)%10;
    if(Z>9)continue;
    for(let zFar=0;zFar<2;zFar++){
      if(Math.floor((Z+zFar)/10)!==0)continue;
      const Y=(Z+1)%10+(Z+zFar)%10;
      for(let f=0;f<2;f++)for(let yFar=0;yFar<2;yFar++){
        if(Math.floor((Y+yFar)/10)!==f)continue;
        const X=Y%10+(7+f)%10;
        all.push({inner_c:c,inner_g:g,E,inner_far5:h,Z,middle_far5:zFar,Y,outer_f:f,outer_far5:yFar,X});
      }
    }
  }
  const middle=[];
  for(let Z=6;Z<=9;Z++)for(let a=0;a<2;a++)for(let h=0;h<2;h++)for(let Y=0;Y<19;Y++){
    if(a!==Math.floor((Z+1)/10)||Math.floor((Z+h)/10)!==0||Y+10*a!==2*Z+1+h)continue;
    middle.push({Z,a,h,Y});
  }
  const outer=[];
  for(const Y of [9,13,14,15,16,17,18])for(let f=0;f<2;f++)for(let h=0;h<2;h++){
    if(f!==Math.floor((Y+h)/10))continue;
    outer.push({Y,f,h,X:Y%10+(7+f)%10});
  }
  function noOverflow(output) {
    let rows=[{source:[],low:0,far:0,low_ports:[],far_ports:[]}];
    for(const v of output){
      const next=[];
      for(const r of rows)for(let q=0;q<19;q++)for(let far=0;far<2;far++){
        const low=Math.floor((q+r.low)/10);
        if(Math.floor((q+far)/10)!==r.far||v+10*(low+r.far)!==2*q+r.low+far)continue;
        next.push({source:[...r.source,q],low,far,low_ports:[...r.low_ports,low],far_ports:[...r.far_ports,far]});
      }
      rows=next;
    }
    return rows;
  }
  const uniq=a=>[...new Set(a)].sort((a,b)=>a-b);
  return {
    schema:"p196.five-six-five-nine-fifth.original-equation-evidence.v1",
    qualification:"Finite original local carry equations only. No orbit is evaluated and no local state is asserted to occur in Canonical(orbit196).",
    coupled:all,complete_coupled_profiles:all.length,middle,outer,
    Z_values:uniq(all.map(r=>r.Z)),Y_values:uniq(all.map(r=>r.Y)),X_values:uniq(all.map(r=>r.X)),
    final_bits:uniq(all.map(r=>r.outer_f)),
    invalid:all.filter(r=>!(r.Z>=6&&r.Z<=9&&(r.Y===9||(r.Y>=13&&r.Y<=18))&&r.X>=11&&r.X<=17&&(!(r.outer_f===0)||(r.Y===9&&r.X===16)))),
    noOverflow56518:noOverflow([5,6,5,18]),
    zero_final_example:all.find(r=>r.outer_f===0),
    one_final_wrap_example:all.find(r=>r.outer_f===1&&r.Y===9),
    native_actions:0,original_orbit_queries:0,accepted_certificate_replays:0
  };
}
return evidence;