function reviewNamespaceAudits(B,fingerprint){
  const checks=[];
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const count=(text,part)=>text.split(part).length-1;
  const selected=(text,re)=>text.split("\n").filter(line=>re.test(line));
  const addLine="open Direct196Overflow\n";
  const specs=[
    {key:"terminal",module:"OneEightLow111FirstHitHeadElevenMinimalTerminalCore",queries:6,literals:3,priorChecks:189},
    {key:"nine",module:"OneEightLow111FirstHitHeadElevenMinimalNinePredecessorCore",queries:6,literals:3,priorChecks:317},
    {key:"width",module:"OneEightLow111FirstHitHeadElevenMinimalWidthExclusionCore",queries:8,literals:4}
  ];
  const observations=[];
  for(const spec of specs){
    const k=spec.key,s=B[k+"Source"],old=B[k+"Old"],cur=B[k+"New"],delta=JSON.parse(B[k+"Delta"]);
    const changes=delta.changes;
    add(k+": exactly one declared group",changes.length===1);
    const ch=changes[0];
    add(k+": source exact pinned original",equal(fingerprint(s),delta.source_unchanged));
    add(k+": prior audit full fingerprint",equal(fingerprint(old),delta.baseline_audit));
    add(k+": current audit full fingerprint",equal(fingerprint(cur),delta.current_audit));
    add(k+": module exact",delta.module===spec.module);
    add(k+": independent of namespace author",delta.author==="/root/uniform_gluing");
    add(k+": unique old span",count(old,ch.before)===1);
    add(k+": unique new span",count(cur,ch.after)===1);
    add(k+": whole forward",old.replace(ch.before,ch.after)===cur);
    add(k+": whole inverse",cur.replace(ch.after,ch.before)===old);
    add(k+": insertion is only exact namespace command",ch.after===addLine+ch.before);
    add(k+": exact UTF8 byte increase",fingerprint(cur).bytes-fingerprint(old).bytes===23);
    add(k+": open absent in prior and unique in current",count(old,addLine)===0&&count(cur,addLine)===1);
    add(k+": erase current command restores every original byte",cur.replace(addLine,"")===old);
    add(k+": exact leaf import",cur.startsWith("import "+spec.module+"\n"));
    add(k+": imports unchanged",equal(selected(old,/^import /),selected(cur,/^import /)));
    add(k+": options unchanged",equal(selected(old,/^set_option /),selected(cur,/^set_option /)));
    add(k+": namespace commands unchanged",equal(selected(old,/^(namespace|end)( |$)/),selected(cur,/^(namespace|end)( |$)/)));
    const pos=old.search(/^theorem /m),now=cur.search(/^theorem /m);
    add(k+": all complete literal headers and proof bodies byte-exact",pos>=0&&now>=0&&old.slice(pos)===cur.slice(now));
    const qs=selected(s,/^#(check|print axioms) /),qo=selected(old,/^#(check|print axioms) /),qn=selected(cur,/^#(check|print axioms) /);
    add(k+": original source ordered output count",qs.length===spec.queries,{count:qs.length});
    add(k+": corrected audit ordered output count",qn.length===spec.queries,{count:qn.length});
    add(k+": all ordered audit outputs unchanged",equal(qo,qn));
    const lit=[...cur.matchAll(/^theorem ([^\s]+)/gm)].map(x=>x[1]);
    add(k+": full literal declaration count",lit.length===spec.literals,{names:lit});
    const aliasCounts=Object.fromEntries(["ZeroGapA.target","ZeroGapA.source","ZeroGapB.target","ZeroGapB.source"].map(a=>[a,count(cur,a)]));
    add(k+": exact ten namespace-qualified aliases retained",equal(aliasCounts,{"ZeroGapA.target":2,"ZeroGapA.source":4,"ZeroGapB.target":2,"ZeroGapB.source":2})&&Object.keys(aliasCounts).every(a=>count(old,a)===aliasCounts[a]),aliasCounts);
    add(k+": new open precedes every affected reference",cur.indexOf(addLine)>=0&&Object.keys(aliasCounts).every(a=>cur.indexOf(addLine)<cur.indexOf(a)));
    add(k+": no new proof or forbidden directive in correction",ch.after.slice(0,ch.after.length-ch.before.length)===addLine&&!/sorry|admit|native_decide|axiom|set_option|import/.test(addLine));
    if(B[k+"Peer"]){
      const p=JSON.parse(B[k+"Peer"]);
      add(k+": retained genuine peer source binding",equal(p.source,fingerprint(s)));
      add(k+": retained genuine peer prior-audit binding",equal(p.full_literal_audit,fingerprint(old)));
      add(k+": retained mathematical comparison count",(p.counts?.current_comparisons??p.current_comparisons)===spec.priorChecks);
      observations.push({key:k,retained_peer:fingerprint(B[k+"Peer"]),old_math_comparisons:spec.priorChecks,rerun:false});
    }
  }
  add("original ZeroGapA defining namespace",B.zeroA.includes("namespace Direct196Overflow.ZeroGapA")&&/^def target /m.test(B.zeroA)&&/^def source /m.test(B.zeroA));
  add("original ZeroGapB defining namespace",B.zeroB.includes("namespace Direct196Overflow.ZeroGapB")&&/^def target /m.test(B.zeroB)&&/^def source /m.test(B.zeroB));
  return {schema:"p196-independent-three-audit-namespace-evidence-v1",reviewer:"/root/audit_existing",checks,counts:{total:checks.length,passed:checks.filter(c=>c.pass).length},retained_history:observations,performed:{native:0,provider:0,old_suites:0,author_suites:0,math_normalizer_reruns:0}};
}
