function reviewSpatialPacket(api, sourceIndex, sources, input, result, H) {
  const checks = [], bindings = [];
  const check = (name, pass, evidence) => checks.push({name, pass: !!pass, ...(evidence === undefined ? {} : {evidence})});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const buffers = {};
  for (const m of api.source_map) {
    const w=sources[m.module], p={git_blob:m.git_blob,bytes:m.bytes,sha256:m.sha256};
    check("source:"+m.module, !!w && eq(H.pin(w.text),p));
    buffers[m.module]=H.utf8(w.text);
  }
  for (const r of [...api.own,...api.called]) {
    const id=r.qualified_name || r.module+"."+r.name, w=sources[r.module], bytes=buffers[r.module], fullBytes=H.utf8(r.full);
    check(id+":source-pin", eq(w.pin,r.source));
    check(id+":whole-utf8-span", r.span.end_byte-r.span.start_byte===fullBytes.length && fullBytes.every((b,j)=>bytes[r.span.start_byte+j]===b));
    check(id+":complete-split", r.type+r.separator+r.body===r.full);
    for (const k of ["full","type","body"]) check(id+":"+k+"-pin", eq(H.pin(r[k]),r[k+"_pin"]));
    check(id+":declaration-name", r.anonymous ? r.kind==="instance" && /^instance\s/.test(r.full) : new RegExp("^(?:@\\[[^\\]]+\\]\\s*)*(?:private )?"+r.kind+" "+r.name.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"(?:\\s|\\b)").test(r.full));
    check(id+":full-body-nonempty", r.body.length>0);
  }
  let ownTotal=0,printTotal=0;
  for (const s of sourceIndex.sources) {
    const w=sources[s.module], rs=api.own.filter(r=>r.module===s.module);
    const declarations=[...w.text.matchAll(/^(?:private )?(?:def|theorem|structure|instance|abbrev)\b/gm)];
    const prints=[...w.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    const imports=[...w.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
    check(s.module+":all-own-declarations",declarations.length===rs.length);
    check(s.module+":print-list",eq(prints,s.prints));
    check(s.module+":print-targets",prints.every(n=>rs.some(r=>r.name===n)));
    check(s.module+":exact-imports",eq(imports,s.imports));
    check(s.module+":bound-imports",imports.every(m=>!!sources[m]));
    check(s.module+":no-proof-holes",!/^\s*(?:axiom|constant|unsafe|partial)\b/m.test(w.text) && !/\b(?:sorry|admit|sorryAx)\b/.test(w.text));
    check(s.module+":limits",w.text.includes("maxHeartbeats 8000000")&&w.text.includes("maxRecDepth 10000"));
    ownTotal+=rs.length;printTotal+=prints.length;
  }
  check("own50",ownTotal===50);
  check("called55",api.called.length===55);
  check("whole15",api.source_map.length===15);
  check("prints14",printTotal===14);
  const budget=api.own.find(r=>r.name==="budgets");
  const rows=[...budget.full.matchAll(/⟨([0-9, ]+)⟩/g)].map(m=>m[1].split(",").map(x=>Number(x.trim())));
  const saved=result.bounded_extension.phase_rows;
  check("literal240",rows.length===240);
  check("saved240",saved.length===240);
  check("input240",input.rows.length===240);
  const fields=["row_moment","low_carry","high_carry","low_carry_moment","high_carry_moment","low_digit_sum","high_digit_sum","low_digit_moment","high_digit_moment"];
  for(let t=0;t<240;t++) {
    const r=saved[t], e=r.extension, i=input.rows[t], values=[r.row_moment,e.low_carry,e.high_carry,e.low_carry_moment,e.high_carry_moment,e.low_digit_sum,e.high_digit_sum,e.low_digit_moment,e.high_digit_moment];
    check("phase:"+t+":ordinal",r.phase===t&&i.phase===t);
    check("phase:"+t+":nine-fields",rows[t].length===9);
    fields.forEach((f,j)=>check("phase:"+t+":"+f,rows[t][j]===values[j]));
    for(const f of ["mass","next_mass","carry"])check("phase:"+t+":retained-"+f,r[f]===i[f]);
    check("phase:"+t+":retained-odd-mass",r.odd_mass===i.odd_width_charge.odd_mass);
    check("phase:"+t+":cyclic-next-budget",r.next_row_moment===saved[(t+1)%240].row_moment);
    bindings.push({phase:t,source_row:rows[t],saved_row:values,result_locator:"bounded_extension.phase_rows["+t+"]"});
  }
  const parts=api.own.filter(r=>/^checked[0-9]{2}$/.test(r.name));
  check("fifteen-finite-parts",parts.length===15);
  for(let j=0;j<15;j++){
    const p=parts.find(r=>r.name==="checked"+String(j).padStart(2,"0"));
    check("part:"+j+":exact-range",!!p&&p.type.includes("(List.range' "+(16*j)+" 16).all"));
    check("part:"+j+":ordinary-kernel-source",!!p&&p.body.trim()==="by\n  decide +kernel");
  }
  check("phase69-saved-low-moment22",saved[69].extension.low_carry_moment===22);
  check("phase69-saved-scalar-carry1",saved[69].scalar_carry===1);
  check("saved-original-split-low11",result.unchanged_original_split.low_carry===11);
  check("saved-affine-final-zero",result.unchanged_original_split.A_mod9===0&&result.unchanged_original_split.B_mod9===0&&result.affine[239].A_mod9===0&&result.affine[239].B_mod9===0);
  check("saved-width-residues",eq(result.unchanged_original_split.compatible_width_residues,[0,1,2,3,4,5,6,7,8]));
  check("source-only-subjects",api.native_invocations===0&&api.physical_evaluations===0);
  return {schema:"p196-spatial-moment-independent-static-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,own:ownTotal,called:api.called.length,whole_sources:api.source_map.length,prints:printTotal,literal_rows:rows.length},checks,bindings,operations:{physical_evaluations:0,arithmetic_query_replays:0,Lean_invocations:0,native_invocations:0}};
}