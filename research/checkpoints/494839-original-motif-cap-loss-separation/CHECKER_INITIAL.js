function checkCapLoss(data,H) {
  let passed=0; const findings=[];
  function ck(topic,ok,detail){if(ok)passed++;else findings.push({topic,detail});}
  const {source,driver,declarations,types,contracts,sdk,closure,addition,reuse,current}=data;
  ck("source identity",H.equal(H.textPin(source.raw),source.pin));
  ck("driver identity",H.equal(H.textPin(driver.raw),driver.pin));
  ck("three complete types",types.types.length===3);
  const audits=x=>[...x.matchAll(/^#print axioms (\\S+)$/gm)].map(m=>m[1]);
  ck("source audit order",H.equal(audits(source.raw),types.ordered_axiom_audits));
  ck("driver audit order",H.equal(audits(driver.raw),types.ordered_axiom_audits));
  ck("complete driver",types.complete_driver_utf8===driver.raw);
  ck("no native tactic",!/(?:native_decide|run_tac|sorry|admit)\\b/.test(source.raw.replace(/\/\-[\s\S]*?\-\//g,"")));
  ck("no new axiom",!/^\\s*(?:axiom|opaque)\\b/m.test(source.raw));
  ck("one exact project import",H.equal([...source.raw.matchAll(/^import (\\S+)$/gm)].map(m=>m[1]),["P196.OriginalMotifCertificate"]));
  for(const d of declarations.declarations){
    ck("own declaration source "+d.name,H.equal(d.source,source.pin));
    ck("own declaration slice "+d.name,source.raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    ck("own declaration identity "+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
    ck("own header identity "+d.name,H.equal(H.textPin(d.full_header),d.header_identity));
    ck("own complete header "+d.name,d.full_declaration.startsWith(d.full_header));
    ck("own byte start "+d.name,H.textPin(source.raw.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);
    ck("own byte end "+d.name,H.textPin(source.raw.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
  }
  for(const t of types.types){
    const d=declarations.declarations.find(d=>d.qualified_name===t.qualified_name);
    ck("complete source type "+t.name,d&&d.full_header===t.complete_source_type);
    ck("complete imported example "+t.name,driver.raw.includes(t.complete_imported_example));
    ck("type identity "+t.name,H.equal(H.textPin(t.complete_imported_type),t.type_identity));
    ck("example identity "+t.name,H.equal(H.textPin(t.complete_imported_example),t.example_identity));
    ck("type source owner "+t.name,H.equal(t.source,source.pin));
    ck("type extent "+t.name,d&&d.source_start_utf16===t.source_start_utf16&&d.source_end_utf16===t.source_end_utf16);
  }
  ck("let-bound conclusion retained",types.types[2].complete_source_type.includes("let L := width")&&types.types[2].complete_source_type.endsWith("lowerPotential (q 0) + 4*nextWidth q L"));
  for(const [kind,doc,key] of [["project",contracts,"whole_suppliers"],["SDK",sdk,"whole_sources"]]){
    for(const w of doc[key])ck(kind+" whole source "+w.module,H.equal(H.textPin(w.full_source_utf8),w.source));
    for(const c of doc.contracts){
      const w=doc[key].find(w=>w.source.git_blob===c.source.git_blob);
      ck(kind+" owner "+c.qualified_name,!!w);
      ck(kind+" declaration slice "+c.qualified_name,!!w&&w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
      ck(kind+" header literal "+c.qualified_name,c.full_declaration.startsWith(c.full_header));
      ck(kind+" declaration identity "+c.qualified_name,H.equal(H.textPin(c.full_declaration),c.declaration_identity));
      ck(kind+" header identity "+c.qualified_name,H.equal(H.textPin(c.full_header),c.header_identity));
      ck(kind+" byte start "+c.qualified_name,!!w&&H.textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);
      ck(kind+" byte end "+c.qualified_name,!!w&&H.textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
    }
  }
  const seen=new Set();
  for(const n of closure.nodes){
    if(n.module==="P196.OriginalMotifCapLossSeparation"){
      ck("own source pending",H.equal(n.source,source.pin)&&n.object===null&&n.status==="OWN_SOURCE_UNCOMPILED");
    }else{
      const r=current.providers[n.qualification.path[1]];
      ck("qualified module "+n.module,r&&r.module===n.module);
      ck("qualified source "+n.module,r&&H.equal(r.source,n.source));
      ck("qualified object "+n.module,r&&H.equal(r.object,n.object));
      ck("qualified exact row "+n.module,r&&H.equal(r,n.original_qualification_row));
      ck("qualified original imports "+n.module,r&&H.equal(r.imports,n.imports));
      ck("supplier whole source "+n.module,H.equal(n.source,n.source_full_readback));
    }
    for(const im of n.imports){if(im.startsWith("P196."))ck("topological import "+n.module+" -> "+im,seen.has(im));}
    seen.add(n.module);
  }
  ck("closure exact counts",closure.nodes.length===14&&closure.counts.qualified_project_providers===13&&closure.counts.pending_parent_sources===0);
  for(const d of addition.documents){
    ck("addition before "+d.role,H.equal(H.textPin(d.before),d.before_pin));
    ck("addition after "+d.role,H.equal(H.textPin(d.after),d.after_pin));
    ck("whole forward "+d.role,d.before.slice(0,d.forward.offset)+d.forward.insert+d.before.slice(d.forward.offset+d.forward.remove.length)===d.after);
    ck("whole inverse "+d.role,d.after.slice(0,d.inverse.offset)+d.inverse.insert+d.after.slice(d.inverse.offset+d.inverse.remove.length)===d.before);
  }
  ck("literal folded head donor",reuse.folded_head.donor_declaration===reuse.folded_head.target_declaration.full_declaration);
  ck("all original edge fields retained",["prefixPath := hp","loop := hl","suffix := PairPath.nil tightPort","terminal := by decide","left_layout := rfl","bridge_layout := rfl","right_layout := rfl","center_layout := rfl"].every(s=>source.raw.includes(s)));
  ck("complete original semantics reused",source.raw.includes("have hs := motif_edge_sound tightEdge k"));
  ck("original actual row retained",source.raw.includes("have ha : Admissible L q := ready_admissible hs.1"));
  ck("no cycle counterexample claim",reuse.concrete_loop.not_a_returned_cycle===true);
  return {schema:"P196_CAP_LOSS_STATIC_RESULTS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:passed+findings.length,passed,findings,native_execution:false,kernel_evaluation:false,scope:"Pure identity, source/type/contract/current-provider checks; finite Lean proof bodies are not executed."};
}