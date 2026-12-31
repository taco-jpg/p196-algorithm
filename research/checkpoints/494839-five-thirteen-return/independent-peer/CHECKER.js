function reviewR13(ctx,H){
  const a=ctx.api, index=ctx.index, checks=[];
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  function check(name,ok,detail){checks.push({name,pass:!!ok,...(!ok?{detail}: {})});}
  function pin(label,raw,wanted){const got=H.textPin(raw);check(label,["git_blob","bytes","sha256"].every(k=>got[k]===wanted[k]),{got,wanted});}
  const wholeRows=[...a.whole_sources,...ctx.own_sources];
  const whole=new Map(wholeRows.map(x=>[x.module,x]));
  check("whole-source module uniqueness",whole.size===wholeRows.length);
  for(const w of wholeRows){
    pin("whole "+w.module,w.full_source,w.source);
    check("literal imports "+w.module,eq(w.imports,[...w.full_source.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))));
  }
  const groups=["own_declarations","retained_defining_contracts","direct_contracts","inherited_profile_contracts"];
  for(const group of groups)for(const d of a[group]){
    const w=whole.get(d.module), label=group+":"+d.qualified_name;
    check(label+" whole owner",!!w&&eq(d.source,w.source));
    if(!w)continue;
    check(label+" exact offset",w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
    pin(label+" full declaration",d.full_declaration,d.declaration_identity);
    check(label+" type prefix",d.full_declaration.startsWith(d.full_type));
  }
  for(const s of index.subjects){
    const w=whole.get(s.module);
    check("subject pin "+s.module,!!w&&eq(s.source,w.source));
    check("subject imports "+s.module,eq(s.imports,w.imports));
    check("subject options "+s.module,eq(s.options,w.full_source.split("\n").filter(x=>x.startsWith("set_option "))));
    check("literal audits "+s.module,eq(s.literal_ordered_audits,w.full_source.split("\n").filter(x=>x.startsWith("#print axioms "))));
    check("no proof holes "+s.module,!/\b(sorry|admit|sorryAx|native_decide|axiom)\b/.test(w.full_source));
    for(const ar of s.audit_records){
      const d=a.own_declarations.find(x=>x.module===s.module&&x.name===ar.name);
      check("public audit "+ar.name,!!d&&d.kind==="theorem"&&d.visibility==="public"&&ar.expected_printed_name===d.qualified_name&&ar.command==="#print axioms "+d.name);
    }
  }
  for(const op of ctx.inverse.operations){
    const s=index.subjects.find(x=>x.relative_source===op.path);
    check("addition inverse "+op.path,op.before===null&&!!s&&eq(op.after,s.source)&&op.after_text===whole.get(s.module).full_source);
  }
  for(const b of a.direct_private_helper_bindings){
    const owner=whole.get(b.binding_module), target=whole.get(b.target_module);
    check("private alias "+b.alias,!!owner&&owner.full_source.includes(b.full_binding));
    check("private target "+b.alias,!!target&&eq(target.source,b.target_source)&&target.full_source.includes(b.target_declaration.full_declaration)&&b.target_declaration.visibility==="private");
    check("local private alias "+b.alias,ctx.actual.includes(b.local_declaration.full_declaration));
  }
  const accepted=new Map(ctx.manifest.providers.map(x=>[x.module,x])),selected=new Map(ctx.selection.subjects.map(x=>[x.module,x]));
  const nodes=new Map(a.current_boundary.nodes.map(x=>[x.module,x]));
  let ac=0,se=0,ou=0;
  for(const n of nodes.values()){
    if(n.status==="ACCEPTED1053_RESTORE_ONLY"){
      const p=accepted.get(n.module);check("accepted source "+n.module,!!p&&eq(p.source,n.source)&&eq(p.imports,n.imports));ac++;
    }else if(n.status.includes("SELECTED_NATIVE61")){
      const s=selected.get(n.module);check("selected source "+n.module,!!s&&eq(s.source,n.source)&&eq(s.imports,n.imports));se++;
    }else{
      const expected=ctx.outside.find(x=>x.module===n.module);
      check("outside source "+n.module,!!expected&&eq(expected.source,n.source));ou++;
    }
  }
  check("exact current boundary counts",ac===536&&se===53&&ou===4,{ac,se,ou});
  check("no missing/cycles",a.current_boundary.missing.length===0&&a.current_boundary.cycles.length===0);
  const edges=new Set(a.current_boundary.edges.map(e=>e.from+"\n"+e.to+"\n"+e.kind));
  check("edge uniqueness",edges.size===a.current_boundary.edges.length);
  for(const n of nodes.values())for(const im of n.imports){
    const project=im.startsWith("P196.");
    check("edge "+n.module+" -> "+im,edges.has(n.module+"\n"+im+"\n"+(project?"project":"sdk"))&&(!project||nodes.has(im)));
  }
  const own=a.own_declarations.find(d=>d.name==="OriginalProfile"), parent=a.direct_contracts.find(d=>d.qualified_name==="W20ScalarT240.Terminal69FiveSeventhColumnRefined.OriginalProfile");
  check("complete105 profile header retained",own.full_type===parent.full_type);
  const parentCall=ctx.actual.match(/prior : Terminal69FiveSeventhColumnRefined\.OriginalProfile ([^\n]+)/)?.[1];
  const names=parentCall?.trim().split(/\s+/);
  check("complete108 arguments width/rows/base plus105",names?.length===108&&new Set(names).size===108,{names});
  check("same early tuple",ctx.actual.includes("p2 z0 y1 J0 J1 J2 J3 J4 A0 A1 :=\n    root.prior.prior.prior.prior.prior.fifth"));
  check("same late object",ctx.actual.includes("old.late_columns five")&&ctx.actual.includes("late.w72value.trans same72nine"));
  check("no11 original supplier",selected.get("P196.W20ScalarT240.Terminal76OneSixthNextFifthElevenClosedActual")?.source.git_blob==="ba67b18c33b06f8a50c221eec2cb2509e06a874e"&&a.parents.not_eleven.native61_index===43);
  check("no11 applied to same flow",ctx.actual.includes("width rows hc base hb n76 v77 v78 v79 z0 A76 B77 C78 D79 flow"));
  check("internal width9",ctx.actual.includes("(old.five_width_nine five)"));
  const cutLines=[
    "J76.val=H rows base 76 7","J77.val=H rows base 77 6",
    "J78.val=H rows base 78 6","J79.val=H rows base 79 6",
    "K0.val=H rows (nextBase base) 0 6","L1.val=H rows (nextBase base) 1 5"];
  for(const line of cutLines)check("physical cut "+line,ctx.actual.includes(line));
  for(const line of [
    "A76.val=(u76+J76.val)/10","B77.val=(r77+J77.val)/10",
    "C78.val=(s78+J78.val)/10","D79.val=(t79+J79.val)/10",
    "A0.val=(n0+K0.val)/10","A1.val=(w1+L1.val)/10"])
    check("adjacent carry "+line,ctx.actual.includes(line));
  check("actual phase2 from same earlier tuple",ctx.actual.includes("q2 := by simpa only [early_selected.2] using early.phase2"));
  check("actual conditional branch retained",ctx.actual.includes("(Q rows base 69).getD 6 0=5 → (Q rows base 69).getD 7 0=13 →"));
  return{schema:"P196_R13_ROOT_INDEPENDENT_STATIC_CHECKS_V1",scope:"Text identities, full caller/cut/supplier bindings; no Lean execution or theorem evaluation",checks,counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length},failed:checks.filter(x=>!x.pass)};
}