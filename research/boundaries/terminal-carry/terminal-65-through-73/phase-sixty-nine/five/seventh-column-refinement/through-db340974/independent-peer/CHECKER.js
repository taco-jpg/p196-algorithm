function reviewRoot5(I,P,extract){
 const checks=[];const add=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const pinEqual=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const by=(a,key)=>new Map(a.map(x=>[x[key],x]));
 const key=(d)=>d.module+"."+d.name;
 const bodyType=d=>{const b=d.full_declaration;if(d.kind==="structure")return b.slice(0,b.indexOf(" where")).trimEnd();const equation=b.search(/\n\s*\|/);const assignment=b.indexOf(":=");return b.slice(0,equation>=0&&(assignment<0||equation<assignment)?equation:assignment).trimEnd();};
 const imports=raw=>[...raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const options=raw=>[...raw.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]);
 for(const k of ["subject_index","subject_api","completion_inverse","documentation_inverse","registry","ledger"]){add("input.identity."+k,pinEqual(P.textPin(I[k].raw),I[k].identity));add("input.full_readback."+k,I[k].readback===true);}
 const A=JSON.parse(I.subject_api.raw),IDX=JSON.parse(I.subject_index.raw),V=JSON.parse(I.completion_inverse.raw),D=JSON.parse(I.documentation_inverse.raw),R=JSON.parse(I.registry.raw),L=JSON.parse(I.ledger.raw),O=I.current_binding_overlay;
 const whole=by(A.whole_sources,"module"),nodes=by(A.current_boundary.nodes,"module"),own=by(A.own_declarations.map(d=>({...d,key:key(d)})),"key"),reg=by(R,"module"),consumed=new Set(L.consumed_source_ids);
 add("api.index_binding",pinEqual(IDX.complete_api,I.subject_api.identity));
 add("api.subjects_count",A.subjects.length===2);add("api.own_count",A.own_declarations.length===44);add("api.retained_count",A.retained_defining_contracts.length===826);add("api.whole_count",A.whole_sources.length===55);
 add("authority.registry1053",R.length===1053&&pinEqual(A.current_boundary.registry,I.registry.identity));add("authority.ledger732",L.count===732&&L.consumed_source_ids.length===732&&consumed.size===732&&pinEqual(A.current_boundary.consumption,I.ledger.identity));
 add("authority.sdk_exact",P.equal(A.current_boundary.sdk_modules,["Std","Lean"]));
 for(const s of A.subjects){
   const raw=s.full_source,ex=extract(raw,s.module,s.source,P),rd=I.direct_source_readbacks.find(x=>x.identity.git_blob===s.source.git_blob);
   add("subject.pin."+s.module,pinEqual(P.textPin(raw),s.source));add("subject.direct_readback."+s.module,rd?.raw===raw&&rd?.readback===true);
   add("subject.imports."+s.module,P.equal(ex.imports,s.imports));add("subject.options."+s.module,P.equal(ex.options,s.options));
   add("subject.own_declarations."+s.module,P.equal(ex.declarations,A.own_declarations.filter(d=>d.module===s.module)));
   add("subject.audit_count."+s.module,ex.audits.length===s.audit_records.length&&s.audits.length===ex.audits.length);
   add("subject.audit_commands."+s.module,P.equal(ex.audits.map(x=>x.command),s.literal_ordered_audits));
   for(let j=0;j<ex.audits.length;j++){const d=ex.declarations.find(x=>x.name===ex.audits[j].name),ar=s.audit_records[j];const expected=d?.visibility==="private"?"_private."+s.module+".0."+d.qualified_name:d?.qualified_name;
     add("subject.audit_record."+s.module+"."+j,!!d&&ar.name===d.name&&ar.qualified_name===d.qualified_name&&ar.visibility===d.visibility&&ar.command===ex.audits[j].command);
     add("subject.printed_name."+s.module+"."+j,s.audits[j]===expected&&ar.expected_printed_name===expected);}
   add("subject.no_untrusted_axiom."+s.module,!/^\s*(axiom|sorry|admit)\b/m.test(raw)&&!/\bunsafe\b/.test(raw));
   add("subject.not_accepted."+s.module,!reg.has(s.module));add("subject.unconsumed."+s.module,!consumed.has(s.source.git_blob));
 }
 for(const w of A.whole_sources){add("whole.pin."+w.module,pinEqual(P.textPin(w.full_source),w.source));add("whole.imports."+w.module,P.equal(imports(w.full_source),w.imports));}
 const all=[...A.own_declarations,...A.retained_defining_contracts];
 add("declarations.unique",new Set(all.map(key)).size===all.length);
 for(const d of all){
  const w=whole.get(d.module)||A.subjects.find(x=>x.module===d.module),id=key(d);
  add("declaration.source."+id,!!w&&pinEqual(d.source,w.source));
  add("declaration.body."+id,!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  add("declaration.identity."+id,pinEqual(P.textPin(d.full_declaration),d.declaration_identity));
  add("declaration.type."+id,bodyType(d)===d.full_type||(d.kind==="structure"&&d.full_type===d.full_declaration.trimEnd()));
 }
 const edges=A.current_boundary.edges,expected=[];
 for(const n of A.current_boundary.nodes)for(const dep of n.imports)expected.push({from:n.module,to:dep,kind:dep.startsWith("P196.")?"project":"sdk"});
 const edgeKey=x=>x.from+"|"+x.to+"|"+x.kind;
 add("graph.nodes_unique",nodes.size===589&&A.current_boundary.nodes.length===589);
 add("graph.edges_exact",P.equal(edges.map(edgeKey).sort(),expected.map(edgeKey).sort()));add("graph.edges_unique",new Set(edges.map(edgeKey)).size===edges.length);
 add("graph.count_project",edges.filter(x=>x.kind==="project").length===1225);add("graph.count_sdk",edges.filter(x=>x.kind==="sdk").length===31);
 const order=new Map(A.current_boundary.topological_modules.map((m,i)=>[m,i]));
 add("graph.topo_nodes",order.size===nodes.size&&A.current_boundary.topological_modules.every(m=>nodes.has(m)));
 for(const e of edges){add("edge.source."+edgeKey(e),nodes.has(e.from));add("edge.target."+edgeKey(e),e.kind==="project"?nodes.has(e.to)&&order.get(e.to)<order.get(e.from):["Std","Lean"].includes(e.to));}
 const reached=new Set();const walk=m=>{if(reached.has(m))return;reached.add(m);for(const d of nodes.get(m)?.imports||[])if(d.startsWith("P196."))walk(d);};A.subjects.forEach(s=>walk(s.module));
 add("graph.root_closure",reached.size===nodes.size&&[...nodes.keys()].every(x=>reached.has(x)));
 add("graph.no_reported_missing_or_cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0);
 let accepted=0,pending=0;
 for(const n of A.current_boundary.nodes){
   const rr=reg.get(n.module);
   if(n.status==="ACCEPTED1053_RESTORE_ONLY"){accepted++;add("accepted.source."+n.module,!!rr&&pinEqual(rr.source,n.source));add("accepted.imports."+n.module,!!rr&&P.equal(rr.imports,n.imports));add("accepted.object."+n.module,!!rr&&P.equal(rr.object,n.current_authority?.object));}
   else {pending++;add("pending.not_accepted."+n.module,!rr||rr.source.git_blob!==n.source.git_blob);add("pending.not_consumed."+n.module,!consumed.has(n.source.git_blob));}
 }
 add("authority.accepted_count",accepted===535);add("authority.pending_count",pending===54);
 for(const w of A.whole_sources){const n=nodes.get(w.module),replace=O.current_whole_sources.find(x=>x.module===w.module);add("whole.current_or_explicit_overlay."+w.module,!!n&&(pinEqual(w.source,n.source)||(!!replace&&pinEqual(replace.source,n.source))));}
 add("overlay.historical_api",pinEqual(O.historical_api,I.subject_api.identity));add("overlay.current_count",O.current_whole_sources.length===2&&O.declaration_bindings.length===40);
 let changed=0;
 for(const w of O.current_whole_sources){const n=nodes.get(w.module),h=O.historical_whole_sources.find(x=>x.module===w.module),ex=extract(w.full_source,w.module,w.source,P);
  add("overlay.whole.pin."+w.module,pinEqual(P.textPin(w.full_source),w.source)&&pinEqual(n?.source,w.source));add("overlay.whole.imports."+w.module,P.equal(ex.imports,h.imports)&&P.equal(ex.imports,n.imports));add("overlay.whole.options."+w.module,P.equal(ex.options,options(h.full_source)));
  add("overlay.whole.audit_order."+w.module,P.equal(ex.audits.map(x=>x.command),[...h.full_source.matchAll(/^#print axioms\s+\S+/gm)].map(x=>x[0])));
  for(const b of O.declaration_bindings.filter(x=>x.module===w.module)){const d=ex.declarations.find(x=>x.name===b.name),hd=A.retained_defining_contracts.find(x=>key(x)===key(b));
   add("overlay.contract.historical."+key(b),P.equal(hd,b.historical));add("overlay.contract.current."+key(b),P.equal(d,b.current));add("overlay.contract.type."+key(b),b.current.full_type===b.historical.full_type);
   const eq=b.current.full_declaration===b.historical.full_declaration;add("overlay.contract.change_flag."+key(b),b.body_identical===eq);if(!eq)changed++;}
 }
 add("overlay.only_two_repair_bodies",changed===2&&O.counts.body_changed===2);
 for(const b of A.direct_private_helper_bindings){
  const w=whole.get(b.binding_module),t=whole.get(b.target_module),u=A.subjects.find(s=>s.module===b.use_module);
  add("alias.binding."+b.alias,!!w&&pinEqual(w.source,b.binding_source)&&w.full_source.includes(b.full_binding));
  add("alias.target."+b.alias,!!t&&pinEqual(t.source,b.target_source)&&t.full_source.includes(b.target_declaration.full_declaration)&&b.target_declaration.visibility==="private");
  add("alias.local."+b.alias,!!u&&pinEqual(u.source,b.use_source)&&u.full_source.includes(b.local_declaration.full_declaration));
  for(const [rname,path]of[["binding",b.import_route],["target",b.target_import_route]])for(let j=0;j+1<path.length;j++)add("alias.route."+b.alias+"."+rname+"."+j,nodes.get(path[j])?.imports.includes(path[j+1]));
 }
 add("completion.before.pin",pinEqual(P.textPin(V.full_before),V.before));add("completion.after.pin",pinEqual(P.textPin(V.full_after),V.after));add("completion.current_subject",V.full_after===A.subjects.find(s=>s.module.endsWith("Actual")).full_source);
 let forward=V.full_before;for(const[opn,op]of V.operations.entries()){add("completion.forward_match."+opn,forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}add("completion.forward_exact",forward===V.full_after);
 let inverse=V.full_after;for(const[opn,op]of [...V.operations].reverse().entries()){add("completion.reverse_match."+opn,inverse.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);inverse=inverse.slice(0,op.offset_utf16)+op.before+inverse.slice(op.offset_utf16+op.after.length);}add("completion.reverse_exact",inverse===V.full_before);
 add("completion.prefix_exact",V.full_before.slice(0,V.preserved_prefix_utf16)===V.full_after.slice(0,V.preserved_prefix_utf16)&&pinEqual(P.textPin(V.full_before.slice(0,V.preserved_prefix_utf16)),V.preserved_prefix_identity));
 const om=A.subjects.find(s=>s.module.endsWith("Actual")).module;const partial=extract(V.full_before,om,V.before,P);
 for(const d of partial.declarations){const now=own.get(key(d));add("completion.old_declaration."+key(d),!!now&&now.full_type===d.full_type&&now.full_declaration===d.full_declaration);}
 for(const f of D.artifacts){const kind=f.name==="DERIVATION.json"?"derivation":"review";add("documentation.before_pin."+kind,pinEqual(P.textPin(f.full_before),D.before[kind]));add("documentation.after_pin."+kind,pinEqual(P.textPin(f.full_after),D.after[kind]));add("documentation.single_text_region."+kind,f.full_before.split(f.old_text).length===2&&f.full_before.replace(f.old_text,f.new_text)===f.full_after);}
 add("documentation.no_source_change",D.source_changes===0&&pinEqual(D.pure,A.subjects[0].source)&&pinEqual(D.actual,A.subjects[1].source));
 add("documentation.current_bindings",pinEqual(D.after.derivation,A.derivation)&&pinEqual(D.after.review,A.author_review)&&pinEqual(I.documentation_inverse.identity,A.documentation_correction));
 const actual=A.subjects[1].full_source;
 add("witnesses.original105",A.witnesses.prior.length===105&&P.equal(A.witnesses.prior,A.witnesses.current));
 add("witnesses.new10nat10bits",A.witnesses.new_nat.length===10&&A.witnesses.new_bits.length===10&&new Set(A.witnesses.new_nat.concat(A.witnesses.new_bits)).size===20);
 add("caller.same_phase72",actual.includes("have same72 : late72=w72e := late.w72value.trans early.w72value.symm"));
 add("caller.old_phase73_cut6",actual.includes("change H rows base 73 6=(t73+H rows base 73 7)/10 at link73")&&actual.includes("rw [←old.prior.acut,←J73cut] at link73"));
 add("caller.old_phase75_cut6",actual.includes("change H rows base 75 6=(z75+H rows base 75 7)/10 at link75")&&actual.includes("rw [←old.prior.ccut,←J75cut] at link75"));
 add("caller.full_prior_retained",actual.includes("prior := old"));
 add("caller.width_internal",actual.includes("have hw9 : 9≤width := by")&&actual.includes("caps_scalar_tail width rows hc (base+67)")&&actual.includes("scalar67_disjoint base s67 hb svalues"));
 add("caller.conditional5",A.caller.extra_public_premises===0&&A.caller.conditional_conclusion.includes("getD 6 0=5 →"));
 add("caller.own_headers",A.own_declarations.filter(d=>d.name.startsWith("caps_phase57_")).every(d=>d.full_type.includes(A.caller.unchanged_assumptions.replace("(hc : capsB width rows=true)","(hc : capsB width rows=true)"))));
 const expectedCuts=[["I68cut","I68.val=H rows base 68 9"],["J69cut","J69.val=H rows base 69 8"],["J70cut","J70.val=H rows base 70 8"],["J71cut","J71.val=H rows base 71 8"],["J72cut","J72.val=H rows base 72 8"],["J73cut","J73.val=H rows base 73 7"],["J74cut","J74.val=H rows base 74 7"],["J75cut","J75.val=H rows base 75 7"]];
 for(const [name,s]of expectedCuts)add("caller.distinct_cut."+name,actual.includes(name+" : "+s));
 add("scope.no_execution",A.execution.lean===0&&A.execution.provider_replay===0&&A.execution.finite_certificate_evaluation===0);
 const failures=checks.filter(x=>!x.pass);return {schema:"P196_ROOT5_INDEPENDENT_STATIC_CHECKS_V1",checks,summary:{total:checks.length,passed:checks.length-failures.length,failed:failures.length,accepted,pending},failures,qualification:"String, hash, declaration, import, identity, inverse 和 current-status checks only; no Lean or certificate evaluation."};
}