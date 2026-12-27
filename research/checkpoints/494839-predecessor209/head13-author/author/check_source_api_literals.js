function checkHeadCoverMetadata(docs, own, called, integrity) {
  const checks=[];
  const check=(name,pass,details={})=>{checks.push({name,pass,...details});};
  const source=docs.source;
  const actual=own.find(r=>r.name==="caps_forced24_code0_head25_cover");
  const h24=JSON.parse(own.find(r=>r.name==="heads24").body.trim());
  const h25=JSON.parse(own.find(r=>r.name==="heads25").body.trim());
  const input=JSON.parse(docs.INPUT.text);
  const headKeys=new Set(h24.map(q=>JSON.stringify(q)));
  check("eight complete own declarations",own.length===8);
  check("34 unique depth13 source literals",h24.length===34&&headKeys.size===34&&h24.every(q=>q.length===13));
  check("13 unique depth12 target literals",h25.length===13&&new Set(h25.map(q=>JSON.stringify(q))).size===13&&h25.every(q=>q.length===12));
  input.source_rows.forEach((q,i)=>check("saved source literal projection",q.length===15&&headKeys.has(JSON.stringify(q.slice(0,13))),{source_index:i}));
  check("fixed4504 input rows",input.source_rows.length===4504);
  check("all original packed-code terms retained",["(b+22)","(b+23)","(b+24)","2*highCarry","4*highCarry","code.val/4=0"].every(s=>actual.type.includes(s)));
  check("actual entry and width preserved",actual.type.includes("15≤width")&&actual.type.includes("forced24_0At"));
  check("single actual depth13 witness",actual.body.includes("obtain ⟨eta, heta, hout⟩ := caps_forward_prefix")&&actual.body.includes("13 (by decide) (by omega)"));
  check("same high carry retained",actual.body.includes("eta.val=highCarry (b+24)")&&actual.body.includes("simpa only [highCarry] using heta"));
  check("conditional same-inlet finite statement",own.find(r=>r.name==="head_step24").type.includes("∀ eta : Fin 2")&&own.find(r=>r.name==="head_step24").type.includes("gateOne 0 q eta.val=true")&&own.find(r=>r.name==="head_step24").type.includes("forwardPrefix 24 q eta.val 12"));
  check("no added future-guard assumptions",!actual.type.includes("h27")&&!actual.type.includes("h36")&&!actual.type.includes("Certificate"));
  check("six axiom-print commands",(source.text.match(/^#print axioms /gm)||[]).length===6);
  check("ordinary pending finite terms",(source.text.match(/decide \+kernel/g)||[]).length===3&&!/\b(?:sorry|admit|native_decide|axiom)\b/.test(source.text.replace(/^#print axioms.*$/gm,"")));
  const byPin=new Map(Object.values(docs).filter(d=>d.module).map(d=>[d.pin.git_blob,d]));
  for(const r of own.concat(called)){
    const d=byPin.get(r.source.git_blob);
    check("complete source present",!!d,{declaration:r.qualified_name});
    if(!d)continue;
    const a=integrity.utf8(d.text).slice(r.start_byte,r.end_byte),b=integrity.utf8(r.full);
    check("exact full declaration interval",a.length===b.length&&a.every((v,i)=>v===b[i]),{declaration:r.qualified_name});
    check("complete type separator body",r.type+r.separator+r.body===r.full,{declaration:r.qualified_name});
    for(const part of ["full","type","body"])check("exact "+part+" pin",JSON.stringify(integrity.pin(r[part]))===JSON.stringify(r[part+"_pin"]),{declaration:r.qualified_name});
  }
  return {schema:"p196-forced24-head-cover-static-comparison-v1",
    status:checks.every(c=>c.pass)?"PASS":"FAIL",check_count:checks.length,
    checks,physical_transition_calls:0,carry_or_guard_evaluations:0,
    Lean_calls:0,finite_certificate_evaluations:0};
}
