function reviewR14Fourteen(inputs, P) {
  const checks=[];
  const check=(name,ok,detail)=>checks.push({name,ok:!!ok,detail:detail??null});
  const eq=(a,b)=>P.equal(a,b);
  const pin=(name,raw,id)=>{const got=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])check(name+"."+k,got[k]===id[k],{expected:id[k],actual:got[k]});};
  const sourceMap=new Map();
  for(const s of [...inputs.whole_supporting_sources,...inputs.subjects]){
    check("module.unique."+s.module,!sourceMap.has(s.module));
    sourceMap.set(s.module,s);
    pin("source."+s.module,s.full_source,s.source);
  }
  pin("historical.actual",inputs.original_actual.full_source,inputs.original_actual.source);
  pin("work",inputs.work.full_text,inputs.work.identity);
  pin("correction",inputs.correction.full_text,inputs.correction.identity);
  for(const s of inputs.subjects){
    check("options."+s.module,eq(s.parsed.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 100000"]));
    check("no.placeholder."+s.module,!/\b(sorry|admit|axiom)\b/.test(s.full_source));
    check("no.evaluation."+s.module,!/#(eval|reduce)|native_decide|unsafe\s/.test(s.full_source));
    for(const d of s.parsed.declarations){
      check("own.source."+d.qualified_name,eq(d.source,s.source));
      check("own.offset."+d.qualified_name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
      check("own.fulltype."+d.qualified_name,d.full_declaration.startsWith(d.full_type));
      pin("own.declaration."+d.qualified_name,d.full_declaration,d.declaration_identity);
    }
    const lines=s.full_source.split("\n").filter(l=>l.startsWith("#print axioms "));
    check("audit.order."+s.module,eq(lines,s.parsed.audits.map(x=>x.command)));
    for(const a of s.parsed.audits){
      const d=s.parsed.declarations.find(d=>d.qualified_name===a.qualified_name);
      check("audit.defining."+a.qualified_name,!!d);
      check("audit.public."+a.qualified_name,d?.visibility!=="private");
    }
  }
  for(const d of inputs.defining_contracts){
    const s=sourceMap.get(d.module);
    check("contract.source."+d.qualified_name,!!s&&eq(d.source,s.source));
    check("contract.fullbody."+d.qualified_name,!!s&&s.full_source.includes(d.full_declaration));
    check("contract.fulltype."+d.qualified_name,d.full_declaration.startsWith(d.full_type));
    pin("contract.declaration."+d.qualified_name,d.full_declaration,d.declaration_identity);
  }
  for(const b of inputs.private_aliases){
    const binding=sourceMap.get(b.binding_module),target=sourceMap.get(b.target_module);
    check("alias.binding."+b.local_alias,!!binding&&eq(binding.source,b.binding_source)&&binding.full_source.includes(b.full_binding));
    check("alias.target."+b.local_alias,!!target&&eq(target.source,b.target_source)&&target.full_source.includes(b.target_declaration.full_declaration));
    check("alias.local."+b.local_alias,b.local_declaration.full_declaration.includes(b.alias));
    check("alias.private."+b.local_alias,b.target_declaration.visibility==="private");
  }
  const before=inputs.original_actual.full_source,current=inputs.subjects[1].full_source,delta=inputs.correction.value;
  check("correction.before",eq(delta.before,inputs.original_actual.source));
  check("correction.after",eq(delta.after,inputs.subjects[1].source));
  check("correction.one.operation",delta.replacements.length===1);
  const [oldText,newText]=delta.replacements[0];
  check("correction.unique.before",before.split(oldText).length===2);
  check("correction.unique.after",current.split(newText).length===2);
  check("correction.forward.whole",before.replace(oldText,newText)===current);
  check("correction.reverse.whole",current.replace(newText,oldText)===before);
  const bp=inputs.original_actual.parsed,cp=inputs.subjects[1].parsed;
  check("correction.imports",eq(bp.imports,cp.imports));
  check("correction.options",eq(bp.options,cp.options));
  check("correction.audits",eq(bp.audits,cp.audits));
  check("correction.declaration.order",eq(bp.declarations.map(d=>d.name),cp.declarations.map(d=>d.name)));
  for(const b of bp.declarations){
    const d=cp.declarations.find(d=>d.name===b.name);
    check("correction.header."+b.name,!!d&&b.full_type===d.full_type);
    if(b.name!=="tail_fourteen_impossible")check("correction.body."+b.name,!!d&&b.full_declaration===d.full_declaration);
  }
  const tokens=[
    "have seed := old.prior.prior.prior.seed",
    "have fwd := old.prior.prior.prior.forward",
    "seed.width_nine",
    "have link1 : L1.val=(s1+J1.val)/10 := seed.L1cut.trans rec1",
    "have link3 : I3.val=(s3+J3.val)/10 := fwd.I3cut.trans rec3",
    "have link4 : I4.val=(s4+J4.val)/10 := fwd.I4cut.trans rec4",
    "old.prior.fifth.xvalue.trans",
    "have upper : x5≤14",
    "have len79 : (Q rows base 79).length=width",
    "ActualPrefixForward.partial_edge_forward 79 _ _ J79.val edge79",
    "have link79 : P79.val=(s79+J79.val)/10 := old.P79cut.trans rec79",
    "ext78.2 (Nat.le_of_lt_succ J78.isLt) ext0.2 (Nat.le_of_lt_succ J0.isLt)",
    "col fourteen (seed.nvalue.trans nfourteen)",
    "full.prior.prior.prior.prior.fourteen",
    "original.fourteen_trace five fourteen",
    "late (late.x0value.trans nfourteen) upper"
  ];
  for(const t of tokens)check("actual.anchor."+t,current.includes(t));
  for(const [name,phase,depth] of [["J1",1,6],["J2",2,6],["J3",3,6],["J4",4,6]]){
    check("fresh.wrapped."+name,current.includes("change "+name+".val=H rows (nextBase base) "+phase+" "+depth+" at "+name+"cut"));
  }
  for(const [name,phase,depth] of [["J78",78,7],["J79",79,7]]){
    check("fresh.late."+name,current.includes("change "+name+".val=H rows base "+phase+" "+depth+" at "+name+"cut"));
  }
  check("fresh.wrapped.J0",current.includes("change J0.val=H rows (nextBase base) 0 7 at J0cut"));
  check("counts.own32",inputs.subjects.reduce((n,s)=>n+s.parsed.declarations.length,0)===32);
  check("counts.audits17",inputs.subjects.reduce((n,s)=>n+s.parsed.audits.length,0)===17);
  check("counts.alias6",inputs.private_aliases.length===6);
  check("no.execution",Object.values(inputs.execution).every(x=>x===0));
  return {schema:"P196_R14_FOURTEEN_INDEPENDENT_STATIC_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS":"FINDINGS",counts:{checks:checks.length,failed:checks.filter(x=>!x.ok).length},checks,execution:inputs.execution};
}
