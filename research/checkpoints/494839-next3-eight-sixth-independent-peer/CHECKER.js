function reviewEightSixthPacket(A,I,D,R,L,S62,H){
 const checks=[],ck=(id,ok)=>checks.push({id,ok:!!ok}),eq=(id,a,b)=>ck(id,H.equal(a,b)),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(id,a,b)=>eq(id,pin(a),pin(b));
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const audits=s=>s.split("\n").filter(l=>/^#print axioms /.test(l));
 const whole=new Map(A.whole_sources.map(s=>[s.module,s])),byHash=new Map(A.whole_sources.map(s=>[s.source.git_blob,s]));
 const graph=A.current_boundary,nodes=new Map(graph.nodes.map(n=>[n.module,n])),reg=new Map(R.map(r=>[r.module,r])),consumed=new Set(L.consumed_source_ids),positions=new Map(graph.topological_modules.map((m,i)=>[m,i]));
 eq("own.sources",A.subjects.length,2);eq("own.declarations",A.own_declarations.length,40);eq("whole.count",whole.size,93);eq("retained.count",A.retained_defining_contracts.length,1317);eq("direct.count",A.direct_contracts.length,29);
 for(const [i,s]of A.whole_sources.entries()){same("whole.identity."+i,H.textPin(s.full_source),s.source);eq("whole.imports."+i,imports(s.full_source),s.imports);ck("whole.node."+i,nodes.has(s.module));if(nodes.has(s.module))same("whole.current_node."+i,s.source,nodes.get(s.module).source);}
 for(const [i,s]of A.subjects.entries()){same("subject.identity."+i,H.textPin(s.full_source),s.source);eq("subject.imports."+i,imports(s.full_source),s.imports);eq("subject.audits."+i,audits(s.full_source),s.literal_ordered_audits);eq("subject.audit_count."+i,s.literal_ordered_audits.length,i===0?18:8);ck("subject.not_consumed."+i,!consumed.has(s.source.git_blob));ck("subject.whole."+i,whole.get(s.module)?.full_source===s.full_source);ck("subject.no_placeholder."+i,!/\b(sorry|admit|native_decide)\b/.test(s.full_source.replace(/\/--[\s\S]*?-\//g,"")));eq("subject.source_path."+i,s.relative_source,s.module.replaceAll(".","/")+".lean");}
 const declarations=[["own",A.own_declarations],["retained",A.retained_defining_contracts],["direct",A.direct_contracts]];
 for(const [kind,rows]of declarations)for(const [i,d]of rows.entries()){
  const source=byHash.get(d.source.git_blob);
  ck(kind+".source_exists."+i,!!source);if(!source)continue;
  same(kind+".source_pin."+i,source.source,d.source);
  ck(kind+".declaration_full."+i,source.full_source.includes(d.full_declaration));
  eq(kind+".offset."+i,source.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);
  same(kind+".declaration_hash."+i,H.textPin(d.full_declaration),d.declaration_identity);
  ck(kind+".full_type_nonempty."+i,typeof d.full_type==="string"&&d.full_type.trim().length>0);
  ck(kind+".full_type_prefix."+i,d.full_declaration.startsWith(d.full_type));
  if(kind==="own"&&d.kind==="theorem"){const at=d.full_declaration.indexOf(":= by");ck(kind+".proof_delimiter."+i,at>=0);if(at>=0)eq(kind+".whole_header."+i,d.full_type,d.full_declaration.slice(0,at).trimEnd());}
 }
 eq("inverse.two_additions",D.operations.length,2);eq("inverse.two_deletions",D.reverse.length,2);
 for(const [i,o]of D.operations.entries()){const s=A.subjects[i],back=D.reverse[D.reverse.length-i-1];eq("inverse.path."+i,o.path,s.relative_source);eq("inverse.before_absent."+i,o.before,null);eq("inverse.whole_after."+i,o.after,s.full_source);same("inverse.after_pin."+i,o.after_identity,s.source);eq("inverse.reverse_path."+i,back.path,o.path);eq("inverse.reverse_before."+i,back.before,o.after);eq("inverse.reverse_absent."+i,back.after,null);same("inverse.reverse_pin."+i,back.before_identity,s.source);}
 for(const [i,b]of A.direct_private_helper_bindings.entries()){
  const binding=byHash.get(b.binding_source.git_blob),target=byHash.get(b.target_source.git_blob);
  ck("alias.binding_source."+i,!!binding);ck("alias.target_source."+i,!!target);
  ck("alias.full_binding."+i,!!binding&&binding.full_source.includes(b.full_binding));ck("alias.full_target."+i,!!target&&target.full_source.includes(b.target_declaration.full_declaration));
  same("alias.target_pin."+i,b.target_declaration.source,b.target_source);ck("alias.private_name."+i,b.full_binding.includes(b.target_module)&&b.full_binding.includes(b.target_qualified_name));
  ck("alias.local_definition."+i,A.subjects[1].full_source.includes("private abbrev "+b.local_alias+" := "+b.alias));
 }
 eq("graph.nodes",nodes.size,610);eq("graph.order_size",positions.size,610);eq("graph.missing",graph.missing,[]);eq("graph.cycles",graph.cycles,[]);
 let accepted=0;const statuses={};
 for(const n of graph.nodes){statuses[n.status]=(statuses[n.status]||0)+1;ck("graph.topological_node."+n.module,positions.has(n.module));if(n.status==="ACCEPTED1073_RESTORE_ONLY"){accepted++;const r=reg.get(n.module);ck("accepted.present."+n.module,!!r);if(r){same("accepted.source."+n.module,n.source,r.source);eq("accepted.imports."+n.module,n.imports,r.imports);eq("accepted.object."+n.module,n.accepted_object,r.object);}}else ck("pending.not_consumed."+n.module,!consumed.has(n.source.git_blob));}
 eq("graph.accepted_count",accepted,550);eq("graph.status_counts",statuses,graph.status_counts);
 let p=0,sdk=0;for(const [i,e]of graph.edges.entries()){const n=nodes.get(e.from);ck("graph.edge_source."+i,!!n&&n.imports.includes(e.to));if(e.kind==="sdk"){sdk++;ck("graph.sdk."+i,!e.to.startsWith("P196."));}else{p++;ck("graph.project_target."+i,nodes.has(e.to));ck("graph.edge_order."+i,positions.get(e.to)<positions.get(e.from));}}
 eq("graph.project_edges",p,1274);eq("graph.sdk_edges",sdk,31);
 for(const n of graph.nodes)eq("graph.exact_imports."+n.module,graph.edges.filter(e=>e.from===n.module).map(e=>e.to).slice().sort(),n.imports.slice().sort());
 const actual=A.subjects[1].full_source,own=A.own_declarations,find=n=>own.find(d=>d.module===A.subjects[1].module&&d.name===n);
 ck("caller.original_binders",find("caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_eight_sixth_profile").full_type.includes(A.original_caller.full_binders.trim()));
 const parent=A.direct_contracts.find(d=>d.module.endsWith("Terminal5TenThreeNineIncomingActual")&&d.name==="OriginalProfile").full_declaration;
 const parentBinders=parent.slice(parent.indexOf("(width"),parent.indexOf(": Prop where")).replace(/\s+/g," ").trim(),ownProfile=find("OriginalProfile").full_declaration;
 eq("caller.same105_binders",ownProfile.slice(ownProfile.indexOf("(width"),ownProfile.indexOf(": Prop where")).replace(/\s+/g," ").trim(),parentBinders);
 ck("caller.prior_retained",ownProfile.includes("prior : Terminal5TenThreeNineIncoming.OriginalProfile"));
 ck("caller.public_no_new_width_or_bit",!/\((hw|eight|five|M2|M3|M4)\s*:/.test(find("caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_eight_sixth_profile").full_type));
 for(const [i,phase]of [2,3,4].entries()){ck("join.coordinate."+phase,actual.includes("s"+phase+"value : s"+phase+"=(Q rows (nextBase base) "+phase+").getD 5 0"));ck("join.new_cut."+phase,actual.includes("cut"+phase+" : M"+phase+".val=H rows (nextBase base) "+phase+" 6"));ck("join.old_cut."+phase,actual.includes("link"+phase+" : I"+phase+".val=(s"+phase+"+M"+phase+".val)/10"));}
 eq("crops",A.crops,[[2,6,6],[3,6,6],[4,6,5]]);
 ck("internal_width",actual.includes("old.prior.prior.prior.seed.width_nine"));
 ck("same_old_fifth_gate",actual.includes("using old.prior.fifth.gate5")&&actual.includes("old.prior.fifth.acut.symm.trans afone"));
 ck("same_old_fifth_image",actual.includes("old.prior.fifth.xvalue.trans"));
 ck("unconditional_zero_both_branches",actual.includes("exact first.2.2.1")&&actual.includes("exact col.old_cut4_zero"));
 const corrected=A.retained_defining_contracts.filter(d=>d.name==="selected_of_equations"&&d.source.git_blob==="c3cae65fe5f75d206b3d96a4da91037c65de53bb");eq("overlay.r14_single_current",corrected.length,1);if(corrected.length)eq("overlay.r14_full_header",corrected[0].full_type,corrected[0].full_declaration.slice(0,corrected[0].full_declaration.indexOf(":= by")).trimEnd());
 const chosen62=new Map(S62.subjects.map(s=>[s.module,s]));const selected=graph.nodes.filter(n=>chosen62.get(n.module)?.source.git_blob===n.source.git_blob).map(n=>({module:n.module,source:n.source,historical_status:n.status,current_qualification:"SELECTED_NATIVE62_OUTCOME_NOT_CLAIMED"}));
 ck("status.own_outside62",A.subjects.every(s=>!chosen62.has(s.module)));
 return {schema:"P196_EIGHT_SIXTH_INDEPENDENT_STATIC_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(c=>!c.ok),selected62_overlay:selected,mathematical_or_certificate_evaluation:false};
}

function reviewEightSixthAuditSupplement(A,rawSources,canonical,S62,H){
 const checks=[],ck=(id,ok)=>checks.push({id,ok:!!ok});
 for(const [i,s]of A.subjects.entries()){
  ck("source.direct_readback."+i,rawSources[i]===s.full_source);
  ck("source.options."+i,H.equal(s.options,s.full_source.split("\n").filter(l=>l.startsWith("set_option "))));
  for(const [j,r]of s.audit_records.entries()){
   const d=A.own_declarations.find(d=>d.module===s.module&&d.name===r.name);
   ck("audit.declaration."+i+"."+j,!!d&&d.visibility==="public"&&r.private===false);
   ck("audit.exact_name."+i+"."+j,!!d&&r.expected_printed_name===d.qualified_name&&r.qualified_name===d.qualified_name);
   ck("audit.command."+i+"."+j,r.command===s.literal_ordered_audits[j]);
  }
 }
 for(const k of ["record","registry","consumed"])ck("canonical."+k,H.equal(A.current_boundary.canonical[k],canonical[k]));
 ck("pair.outside62_exact",A.subjects.every(s=>!S62.subjects.some(v=>v.source.git_blob===s.source.git_blob)));
 return checks;
}
