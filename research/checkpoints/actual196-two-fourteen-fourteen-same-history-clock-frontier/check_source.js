function checkSource(I,H){
  const records=[];
  const check=(id,ok,details=null)=>records.push({id,pass:!!ok,details});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function decls(s){const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);const full=s.slice(m.index,end).trimEnd()+"\n";const at=full.indexOf(":= by");return {name:m[3],private:!!m[1],full,header:at<0?full:full.slice(0,at),body:at<0?"":full.slice(at),start:m.index};});}
  function incoming(y) {
  const out=[];
  for(const growth of [0,1]){
    function go(prefix,lo,hi,low,high){
      const i=prefix.length;
      if(i===y.length){out.push({growth,prefix,low,high});return;}
      for(let x=(i===0?1:0);x<=18;x++)for(let b=0;b<=1;b++){
        const a=Math.floor((x+lo)/10);
        if(Math.floor((x+b)/10)!==hi)continue;
        const emit=growth===0?2*x+lo+b-10*(a+hi):
          i===0?x+1-10*a:(x+lo)%10+(prefix[i-1]+hi)%10;
        if(emit!==y[i])continue;
        go([...prefix,x],a,b,[...low,a],[...high,b]);
      }
    }
    go([],0,growth,[0],[growth]);
  }
  return out;
}
  const ds=decls(I.source), pubs=ds.filter(d=>!d.private);
  check("source.hash",same(H(I.source),I.api.source));
  check("audit.hash",same(H(I.audit),I.api.audit));
  check("source.no_holes_or_new_axioms",!/(^|\s)(sorry|admit|axiom|native_decide)\b/m.test(I.source));
  check("source.native_pending",I.source.includes("SOURCE_ONLY_UNCOMPILED")&&I.api.native_acceptance===false);
  check("source.public_count",pubs.length===3);
  check("source.declaration_count",ds.length===26);
  for(let n=0;n<pubs.length;n++){
    const p=pubs[n],a=I.api.endpoints[n],raw=p.header.slice(("theorem "+p.name).length);
    check("api."+n+".name",a.name===I.api.module+"."+p.name);
    check("api."+n+".complete_type",raw===a.raw_type);
    check("api."+n+".type_hash",same(H(raw),a.raw_type_hash));
    check("api."+n+".imported_full_example",I.audit.includes("example"+raw+":= by\n  exact "+a.name+"\n    "+a.explicit_callers.join(" ")));
    check("api."+n+".caller_count",a.explicit_callers.length===[9,11,9][n]);
    check("api."+n+".axiom_print",I.source.includes("#print axioms "+a.name)&&I.audit.includes("#print axioms "+a.name));
  }
  const parent=decls(I.parent.content).find(d=>d.name==="actual196_two_fourteen_fourteen_one_branch_minimal_width");
  let current=pubs[2].header.replace(pubs[2].name,parent.name);
  for(let i=I.frames.length-1;i>=0;i--){
    const f=I.frames[i];
    check("parent.frame."+i+".unique",current.split(f.after).length===2);
    current=current.replace(f.after,f.before);
  }
  check("parent.full_header_restored",current===parent.header);
  const pStart="      Canonical (orbit 196 (k-1)) p W";
  check("parent.all_retained_rows_literal",pubs[2].header.slice(pubs[2].header.indexOf(pStart))===parent.header.slice(parent.header.indexOf(pStart)));
  const gStart="             (carry (columnSum a L) L = 1";
  const gEnd="      Canonical (orbit 196 (k-1)) p W";
  const clip=s=>s.slice(s.indexOf(gStart),s.indexOf(gEnd));
  check("parent.growing_arm_literal",clip(pubs[2].header)===clip(parent.header));
  check("proof.same_r",pubs[2].body.includes("(k-3) (W-2) r hcanR (by omega)"));
  check("proof.same_a",pubs[2].body.includes("(k-4) L h a hcanA (by omega) hh"));
  check("proof.growing_witnesses_retained",pubs[2].body.includes("exact Or.inr hgA"));
  check("proof.all_parent_witnesses_returned",pubs[2].body.includes("hcanP,hadmP,hngP,hnextP,hjoinP,hprefixP,hlowP,hhighP,")&&pubs[2].body.includes("hcanQ,hadmQ,hgQ,hnextQ,hjoinQ,hprefixQ,hlowQ,hhighQ,")&&pubs[2].body.includes("hcanR,hadmR,hgR,hnextR,hjoinR,hprefixR,hlowR,hhighR"));
  check("proof.no_extra_frontier_hypothesis",!pubs[2].header.slice(0,pubs[2].header.indexOf("16 ≤ k")).includes("Frontier"));
  const old=decls(I.v0.content),sameNames=ds.filter(d=>old.some(o=>o.name===d.name));
  check("reuse.literal_declaration_count",sameNames.length===17);
  sameNames.forEach(d=>check("reuse."+d.name,d.full===old.find(o=>o.name===d.name).full));
  const canonical=(type,n)=>type.match(new RegExp("Canonical \\(orbit 196 \\(k-"+n+"\\)\\)","g"))||[];
  for(const n of [1,2,3,4])check("zero.clock."+n,canonical(pubs[0].header,n).length===1);
  for(const n of [1,2])check("nongrowing.clock."+n,canonical(pubs[1].header,n).length===1);
  for(const [i,c] of I.finite.entries()){
    const actual=incoming(c.y);
    check("finite.exact_inverse."+i,same(actual,c.solutions),{target:c.y,solutions:actual});
    for(const [j,r] of actual.entries()){
      check("finite.low_carry."+i+"."+j,r.low[0]===0&&r.prefix.every((x,k)=>r.low[k+1]===Math.floor((x+r.low[k])/10)));
      check("finite.high_carry."+i+"."+j,r.high[0]===r.growth&&r.prefix.every((x,k)=>r.high[k]===Math.floor((x+r.high[k+1])/10)));
    }
  }
  for(const dep of I.dependencies){
    check("dependency."+dep.key+".git",H(dep.content).git_blob===dep.git_blob);
  }
  const failed=records.filter(r=>!r.pass);
  return {schema:"p196-author-source-check-v1",status:failed.length?"AUTHOR_CHECK_FAILED":"AUTHOR_SOURCE_CHECK_PASS_NATIVE_PENDING",checks_passed:records.length-failed.length,checks_failed:failed.length,native_acceptance:false,lean_processes:0,records};
}
