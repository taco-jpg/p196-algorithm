(() => {
  const rows = {
    r:[3,18,18,9,9,18,18,3],
    h:[7,17,18,0,0,18,17,7],
    q:[15,15,17,1,1,17,15,15],
    a:[6,12,14,9,2,9,14,12,6],
    target:[13,5,9,9,6,9,9,5,13]
  };
  const bits=[0,1];
  const pairs=bits.flatMap(b=>bits.map(c=>({b,c})));
  const triples=pairs.flatMap(p=>bits.map(d=>({...p,d})));
  const checks=[];
  function cell(x,l,u,h,z,y) {
    return x<=18 && l<=1 && u<=1 && h<=1 && z<=1 &&
      u===Math.floor((x+l)/10) && h===Math.floor((x+z)/10) &&
      y===(x+l)%10+(x+z)%10;
  }
  function ng(name,parameters,spec) {
    let cases=0,satisfiers=0; const counterexamples=[];
    for(const p of parameters) for(let x=0;x<=18;x++)
      for(let u=0;u<=1;u++) for(let z=0;z<=1;z++) {
        cases++; const s=spec(p,x,u,z);
        if(cell(x,s.l,u,s.h,z,s.y)) {
          satisfiers++; if(!s.ok) counterexamples.push({p,x,u,z});
        }
      }
    checks.push({name,cases,satisfiers,counterexamples});
  }
  ng("ng_fifteen",[{}],(_,x,u,z)=>({l:0,h:0,y:15,ok:x===7&&u===0&&z===1}));
  ng("ng_q_second",bits.map(b=>({b})),({b},x,u,z)=>({l:0,h:1,y:6+9*b,ok:x===13+4*b&&u===1&&z===b}));
  ng("ng_q_third",pairs,({b,c},x,u,z)=>({l:1,h:b,y:8+9*c,ok:x===3+10*b+5*c&&u===b&&z===1-c}));
  ng("ng_q_fourth",triples,({b,c,d},x,u,z)=>({l:b,h:1-c,y:1+9*d,ok:x===10*(1-c)+(5-b)*d&&u===1-c&&z===(b+d+1)%2}));
  ng("ng_seven",[{}],(_,x,u,z)=>({l:0,h:0,y:7,ok:x===3&&u===0&&z===1}));
  ng("ng_h_second",bits.map(b=>({b})),({b},x,u,z)=>({l:0,h:1,y:13+4*b,ok:x===16+2*b&&u===1&&z===1}));
  ng("ng_h_third",pairs,({b,c},x,u,z)=>({l:1,h:1,y:3+10*b+5*c,ok:x===11+5*b+2*c&&u===1&&z===c}));
  ng("ng_h_fourth",triples,({b,c,d},x,u,z)=>({l:1,h:c,y:10*(1-c)+(5-b)*d,ok:x===4+5*c+(3-b)*d&&u===c&&z===1-(1-b)*d}));
  function grow(name,prior,previous,target) {
    let cases=0,satisfiers=0; const counterexamples=[];
    for(const v of prior)for(let x=0;x<=18;x++)for(const u of bits)
      for(const z of bits)for(const t of bits)for(const b of bits) {
        cases++;
        if(u===Math.floor((x+v)/10)&&z===Math.floor((x+t)/10)&&
            target(b)===(x+v)%10+(previous(v)+z)%10) {
          satisfiers++;
          const wanted = name==="g_h_second" ? [0,6+9*z] :
            name==="g_h_third" ? [1,2+9*z] : [1,3+9*z];
          if(b!==wanted[0]||x!==wanted[1]||u!==z)
            counterexamples.push({x,u,v,z,t,b});
        }
      }
    checks.push({name,cases,satisfiers,counterexamples});
  }
  grow("g_h_second",[1],()=>16,b=>13+4*b);
  grow("g_h_third",bits,v=>6+9*v,b=>3+5*b);
  grow("g_h_fourth",bits,v=>2+9*v,b=>5*b);
  {
    let cases=0,satisfiers=0; const counterexamples=[];
    for(let x=0;x<=18;x++) for(const z of bits) for(let u=0;u<=2;u++) {
      cases++;
      if(1===Math.floor((x+z)/10) && 7+10*u===x+1) {
        satisfiers++; if(x!==16||u!==1) counterexamples.push({x,u,z});
      }
    }
    checks.push({name:"g_outer_seven",cases,satisfiers,counterexamples,
      coverage:"x<=18 and 7+10*u=x+1 imply u<=1; checking u=0,1,2 covers every possible natural solution."});
  }
  function actual(row) {
    const carries=[0],output=[];
    for(const x of row) {
      const n=x+carries[carries.length-1];
      output.push(n%10);carries.push(Math.floor(n/10));
    }
    const terminal=carries[carries.length-1];
    const extended=terminal===0?output:output.concat([terminal]);
    return {width:row.length,carries,terminal,output,nextWidth:extended.length,
      nextColumns:extended.map((x,i)=>x+extended[extended.length-1-i])};
  }
  const physical=Object.fromEntries(["r","h","q","a"].map(k=>[k,actual(rows[k])]));
  const edges=[["r","h"],["h","q"],["q","a"],["a","target"]].map(([s,t])=>
    ({source:s,target:t,complete_equal:JSON.stringify(physical[s].nextColumns)===JSON.stringify(rows[t])}));
  const admissible=Object.fromEntries(Object.entries(rows).map(([k,v])=>[k,
    v.length>0&&v[0]>0&&v.every((x,i)=>x<=18&&x===v[v.length-1-i]&&(i!==v.length-1-i||x%2===0))]));
  const localProfiles=triples.map(({b,c,d})=>({
    q_actual_high_bits:[b,c,d],
    q_head:[15,6+9*b,8+9*c,1+9*d],q_low:[1,b,c,d],
    h_head:[7,13+4*b,3+10*b+5*c,10*(1-c)+(5-b)*d],
    h_low:[0,1,b,1-c],h_high:[1,b,1-c,(b+d+1)%2],
    r_ng_head:[3,16+2*b,11+5*b+2*c,4+5*c+(3-b)*d],
    r_ng_low:[0,1,1,c],r_ng_high:[1,1,c,1-(1-b)*d]
  }));
  return {
    schema:"p196-growing-q-four-row-local-arithmetic-v1",
    scope:"Bounded scalar checks and direct forward verification of one supplied physical control; no inverse row census.",
    scalar_checks:checks,
    local_profiles:localProfiles,
    growing_r_selected_q_bits:[0,1,1],
    control:{rows,actual:physical,edges,admissible},
    result:{all_scalar_checks_pass:checks.every(x=>x.counterexamples.length===0),
      all_control_edges_pass:edges.every(x=>x.complete_equal),
      all_rows_admissible:Object.values(admissible).every(Boolean)},
    qualification:"Finite arithmetic is not Lean acceptance. Necessary local profiles do not assert realization for every bit mask or original196 occurrence."
  };
})()

