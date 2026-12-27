function verifyScalarFibers() {
  const results = [];
  const div = x => Math.floor(x / 10);
  function record(name, total, witnesses, failures) {
    if (failures.length) throw Error(name + ": counterexample " + JSON.stringify(failures[0]));
    results.push({ name, checked_assignments: total, satisfying_assignments: witnesses.length, witnesses, failures });
  }
  {
    let total=0; const witnesses=[], failures=[];
    for(let p=0;p<=9;p++)for(let v=0;v<=18;v++)for(let t=0;t<=1;t++){
      total++;const e=div(p+1),s=div(v+e),q=div(v+t),y=(v+e)%10+(p+q)%10,m=(5+9*t+s)%10+(v+t)%10;
      const delta=div(9+(p+1)%10),eps=div(y+delta),a=(y+delta)%10+(y+div(m))%10,b=(m+eps)%10+m%10;
      if(p===3||p===7||div(m+eps)!==0||b===18||!(a===7||a===15))continue;
      const w={p,v,t,e,s,q,y,m,delta,eps,a,b}; witnesses.push(w);
      if(!(p<=8&&[1,2,3].includes(v%9)&&y===p+v%9&&m===5+v%9&&a===2*(p+v%9)+1&&b===10+2*(v%9)))failures.push(w);
    }record("residue_five_odd_head",total,witnesses,failures);
  }
  for(const kind of [1,4]){
    let total=0; const witnesses=[], failures=[];
    for(let z=0;z<=(kind===1?10:11);z++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++)for(let f=0;f<=1;f++){
      total++;const x=(z+1)%10+(z+c)%10,g=div(x+d),y=x%10+(kind===1?0:2)+g,v=(y+1)%10+(y+f)%10;
      if(div(z+c)!==0||div(y+f)!==(kind===1?1:0)||v%9!==(kind===1?2:3))continue;
      const w={z,c,d,f,x,g,y,v};witnesses.push(w);
      const ok=kind===1?(v===2&&y===10&&f===1&&x===9&&g===1&&d===1):
        (v===12&&y===5&&f===1&&((x===3&&z===1&&c===0&&g===0)||(x===12&&z===5&&c===1&&g===1)));
      if(!ok)failures.push(w);
    }record(kind===1?"second_one_fiber":"second_four_fiber",total,witnesses,failures);
  }
  {
    let total=0;const witnesses=[],failures=[];
    for(let y=0;y<=13;y++)for(let f=0;f<=1;f++){total++;const a=y%10+(y+f)%10;
      if(div(y+f)!==1||a%9!==5)continue;const w={y,f,a};witnesses.push(w);if(!(y===12&&f===1&&a===5))failures.push(w);}
    record("small_five_preimage",total,witnesses,failures);
  }
  {
    let total=0;const witnesses=[],failures=[];
    for(let z=0;z<=18;z++)for(let h=0;h<=1;h++){total++;if(div(z+h)===1&&z%10+(z+h)%10===18){const w={z,h};witnesses.push(w);failures.push(w);}}
    record("odd_zero_low_eighteen_impossible",total,witnesses,failures);
  }
  {
    let total=0;const witnesses=[],failures=[];
    for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let h104=0;h104<=1;h104++)for(let f=0;f<=1;f++){
      total++;if(![7,15].includes(a)||![12,14,16].includes(b))continue;
      const a91=a%10+div(a+1),a92=(b+div(a))%10+(a+1)%10,a101=2*((a91+1)%10),a102=a92%10+(a92+1)%10;
      const a103=(b+div(a92))%10+(b+1)%10,h103=div(a103+h104),h102=div(a102+h103);
      const a111=a101%10+1,a112=(a102+1)%10+(a101+h102)%10,g=div(a112+f);
      if(!((a111===1&&g===0)||(a111===3&&g===0)||(a111===5&&g===1)||(a111===7&&g===1)))continue;
      const w={a,b,h104,f,a91,a92,a101,a102,a103,h103,h102,a111,a112,g};witnesses.push(w);
      if(!((a===7&&b===14)||(a===15&&b===16)))failures.push(w);
    }record("late_clock_pair_scalar_reduction",total,witnesses,failures);
  }
  {
    let total=0;const witnesses=[],failures=[];
    for(let U=0;U<=18;U++)for(let V=0;V<=18;V++)for(const W of [4,13])for(let p=0;p<=1;p++){
      total++;const t=div(W+1),q=div(V+t),r=div(V+p),B=(V+p)%10+(U+q)%10,C=(W+r)%10+(V+t)%10;
      if(!(q<=1&&r<=1&&t<=1&&div(U+q)===p&&U===4+9*p&&((B===2&&C===5)||(B===7&&C===7))))continue;
      const w={U,V,W,p,q,r,t,B,C};witnesses.push(w);if(!(V%9===3&&W%9===4))failures.push(w);
    }record("final_two_residues",total,witnesses,failures);
  }
  return {schema:"e8-margin-two-five-independent-scalar-checks-v1", scope:"Finite checks of the exact scalar helper hypotheses; no physical realization or Lean compilation claim",results};
}
