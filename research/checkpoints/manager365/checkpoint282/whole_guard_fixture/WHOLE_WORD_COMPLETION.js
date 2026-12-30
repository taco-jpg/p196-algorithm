return function(domain,phaseRows){
  if(domain.oldest_width!==48||domain.candidate_count!==24187)throw Error("Frozen domain mismatch");
  const mod=(x,m)=>((x%m)+m)%m;
  const palindrome=d=>d.every((v,i)=>v===d[d.length-1-i]);
  const pair=d=>d.map((v,i)=>v+d[d.length-1-i]);
  function columnRow(q,digits){
    const n=q.length,c=[0];
    for(const a of q)c.push(Math.floor((a+c[c.length-1])/10));
    const out=q.map((a,i)=>(a+c[i])%10);
    if(c[n]===1)out.push(1);else if(c[n]!==0)throw Error("Nonbinary carry");
    return {width:n,digits_lsf:digits,columns:q,carries:c,outer_carry:c[n],
      next_digits:out,next_width:out.length,next_columns:pair(out)};
  }
  function realize(q,mode){
    const low0=mode?6:1;
    let states=new Map([[mod(2*low0-q[0],11),[low0]]]);
    const less=(a,b)=>{for(let j=0;j<a.length;j++){if(a[j]!==b[j])return a[j]<b[j];}return false;};
    for(let i=1;i<24;i++){
      const next=new Map();
      for(const [r,ds]of states)for(let d=Math.max(0,q[i]-9);d<=Math.min(9,q[i]);d++){
        const nr=mod(r+(i%2?-1:1)*(2*d-q[i]),11),nd=ds.concat(d);
        if(!next.has(nr)||less(nd,next.get(nr)))next.set(nr,nd);
      }
      states=next;
    }
    const lows=states.get(0);if(!lows)return null;
    const d=Array(48).fill(0);
    for(let i=0;i<24;i++){d[i]=lows[i];d[47-i]=q[i]-lows[i];}
    return d;
  }
  const mix=(x,y,a,b)=>(y+Math.floor((x+a)/10))%10+(x+Math.floor((y+b)/10))%10;
  const lowGuard=(a,l,h)=>(a===9&&l+h>=1)||(a!==9&&2*(a%10)+l+h<=9);
  const outcomes=[],counts={};let witness=null;
  function fail(k,reason){outcomes.push(k.concat(reason));counts[reason]=(counts[reason]||0)+1;}
  outer:for(const b of domain.boundaries)for(let z=0;z<=18;z++)for(let fill=0;fill<=18;fill++){
    const key=[b.mode,b.x,b.y,z,fill],q=Array(48).fill(fill);
    for(const [i,a]of [[0,b.mode?15:3],[1,b.x],[2,b.y],[3,z]])q[i]=q[47-i]=a;
    const h=columnRow(q,null);
    if(h.outer_carry!==b.mode){fail(key,"oldest_mode");continue;}
    const p=columnRow(h.next_columns,h.next_digits),P=p.width;
    if(P!==48+b.mode||p.outer_carry!==0||p.columns[0]!==6||p.carries[P-1]!==1){fail(key,"complete_p_mode_head_inlet");continue;}
    const g=columnRow(p.next_columns,p.next_digits);
    if(g.width!==P||g.columns[0]!==13||g.outer_carry!==1){fail(key,"complete_g_head_carry");continue;}
    const r=columnRow(g.next_columns,g.next_digits);
    if(r.width!==P+1||r.outer_carry!==0){fail(key,"first_zero_carry");continue;}
    const s=columnRow(r.next_columns,r.next_digits);
    if(s.width!==P+1||s.outer_carry!==0){fail(key,"second_zero_carry");continue;}
    const ports=[h.carries[45],p.carries[P-3],g.carries[P-3],r.carries[P-2]];
    if(!b.allowed_ports.some(a=>a.every((x,i)=>x===ports[i]))){fail(key,"stored_correlated_ports");continue;}
    const coeff=Array.from({length:P+1},(_,i)=>i===0||i===P?g.columns[0]%10+1:
      mix(g.columns[i-1],g.columns[i],g.carries[i-1],g.carries[P-1-i]));
    if(!coeff.every((a,i)=>a===r.columns[i]))throw Error("sourceCoefficient equality failure");
    const guards=coeff.map((a,i)=>({i,a,left:r.carries[i],right:r.carries[P-i],holds:lowGuard(a,r.carries[i],r.carries[P-i])}));
    const bad=guards.find(x=>!x.holds);
    if(bad){fail(key,"full_guard_at_"+bad.i);continue;}
    if([p,g,r,s].some(x=>palindrome(x.digits_lsf))||!palindrome(s.next_digits)){fail(key,"relative_first_palindrome");continue;}
    const residue9=q.slice(0,24).reduce((a,x)=>a+x,0)%9;
    const phase=phaseRows.find(x=>x.mod9===residue9);
    if(!phase){fail(key,"actual_scalar_residue9");continue;}
    const hd=realize(q,b.mode);
    if(!hd){fail(key,"canonical_residue11_split");continue;}
    h.digits_lsf=hd;
    const f=columnRow(s.next_columns,s.next_digits);
    const rows=[h,p,g,r,s,f];
    for(const x of rows){
      if(x.digits_lsf.some(d=>d<0||d>9)||x.digits_lsf.at(-1)===0)throw Error("Canonical digit bounds");
      if(!pair(x.digits_lsf).every((a,i)=>a===x.columns[i]))throw Error("Actual paired-column mismatch");
      x.value=[...x.digits_lsf].reverse().join("");
      x.palindrome=palindrome(x.digits_lsf);
      x.mod9=Number(BigInt(x.value)%9n);x.mod11=Number(BigInt(x.value)%11n);x.mod99=Number(BigInt(x.value)%99n);
    }
    if(rows[0].mod99!==phase.mod99)throw Error("Residue realization mismatch");
    const integerJoins=[];
    for(let i=0;i<5;i++){
      const a=BigInt(rows[i].value),rev=BigInt([...rows[i].value].reverse().join(""));
      integerJoins.push({from:rows[i].value,reverse:rev.toString(),to:rows[i+1].value,exact:a+rev===BigInt(rows[i+1].value)});
    }
    if(integerJoins.some(x=>!x.exact))throw Error("Exact integer join failed");
    const centre=r.width%2?{parity:"odd",index:(r.width-1)/2,coefficient:r.columns[(r.width-1)/2],
      digit:r.digits_lsf[(r.width-1)/2],port:r.carries[(r.width-1)/2],
      even_coefficient:r.columns[(r.width-1)/2]===2*r.digits_lsf[(r.width-1)/2],
      reduced_guard:r.columns[(r.width-1)/2]%10+r.carries[(r.width-1)/2]<=4}
      :{parity:"even",indices:[r.width/2-1,r.width/2],coefficient:r.columns[r.width/2-1],
        ports:[r.carries[r.width/2-1],r.carries[r.width/2]],
        identical_coefficients:r.columns[r.width/2-1]===r.columns[r.width/2],
        shared_carry_recursion:r.carries[r.width/2]===Math.floor((r.columns[r.width/2-1]+r.carries[r.width/2-1])/10),
        guard:lowGuard(r.columns[r.width/2-1],r.carries[r.width/2-1],r.carries[r.width/2])};
    const phaseChecks=rows.map((x,i)=>({relative:i,hypothetical_clock:phase.hypothetical_clock+i,
      mod9:x.mod9,mod11:x.mod11,mod99:x.mod99,
      expected_mod9:(phase.mod9*2**i)%9,mod9_match:x.mod9===(phase.mod9*2**i)%9,mod11_zero:x.mod11===0}));
    if(rows.slice(0,5).some(x=>x.palindrome)||!f.palindrome)throw Error("First hit5");
    if(phaseChecks.some(x=>!x.mod9_match||!x.mod11_zero))throw Error("Necessary phase consistency");
    outcomes.push(key.concat("COMPLETE_WITNESS"));counts.COMPLETE_WITNESS=1;
    witness={selected_parameters:{mode:b.mode,x:b.x,y:b.y,z,fill},rows,integerJoins,
      ports,stored_tuple:[b.x,b.y,...ports],source_coefficients:coeff,full_guard:guards,
      centre,phaseChecks,
      criterion:{two_full_incoming_maps:true,oldest_width:48,source_head13:true,
        full_SourceGuard:guards.every(x=>x.holds),clock100:g.outer_carry===1&&r.outer_carry===0&&s.outer_carry===0,
        first_relative_palindrome5:true,oldest_original_FwdW3_membership:"INHERITED_FROM_STORED635_ROW_PENDING_DIRECT_ORIGINAL_LOOKUP",
        whole_reflection_and_centre:true,necessary_actual_scalar_phase:true,actual196_occurrence:false}};
    break outer;
  }
  return {schema:"p196.frozen.whole-word-centre-result.v1",classification:"COMPUTATIONAL_EVIDENCE_ONLY_PENDING_LEAN_CERTIFICATE",
    frozen_candidate_count:domain.candidate_count,tested:outcomes.length,unentered:domain.candidate_count-outcomes.length,
    outcomes,counts,witness,
    negative_scope:witness?null:"Only this frozen finite domain; no all-width incompatibility proved.",
    seed_trajectory_survey:false,original_classifier_regenerated:false,old_fixtures_changed:false,native_calls:0,host_calls:0};
};