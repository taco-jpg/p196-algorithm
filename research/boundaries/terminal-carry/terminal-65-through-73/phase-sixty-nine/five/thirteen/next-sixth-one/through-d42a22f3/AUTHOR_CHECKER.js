function checkR13NextSixth(api,baseline,inverse,registry,ledger,selection,P){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}:{})});
 const eq=P.equal,pin=(raw,p)=>{const q=P.textPin(raw);return !!p&&q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 const whole=new Map(api.whole_sources.map(s=>[s.module,s])),nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n])),reg=new Map(registry.map(r=>[r.module,r])),consumed=new Set(ledger.consumed_source_ids),selected=new Map(selection.subjects.map(s=>[s.module,s]));
 const declKey=d=>d.module+"|"+d.qualified_name,ret=new Map(api.retained_defining_contracts.map(d=>[declKey(d),d])),ownDecl=new Map(api.own_declarations.map(d=>[declKey(d),d]));
 ck("canonical.registry1073",registry.length===1073);ck("canonical.consumed756",ledger.count===756&&consumed.size===756);
 ck("selection71",selection.subjects.length===71);ck("selection.audits542",selection.subjects.reduce((n,s)=>n+s.audits.length,0)===542);
 ck("own.sources2",api.subjects.length===2);ck("own.declarations28",api.own_declarations.length===28);ck("own.audits15",api.subjects.reduce((n,s)=>n+s.audits.length,0)===15);
 for(const s of api.subjects){
  ck("own.pin."+s.module,pin(s.full_source,s.source));
  ck("own.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+(\S+)$/gm),m=>m[1])));
  ck("own.options."+s.module,eq(s.options,Array.from(s.full_source.matchAll(/^set_option\s+.*$/gm),m=>m[0])));
  ck("own.audit.order."+s.module,eq(s.literal_ordered_audits,Array.from(s.full_source.matchAll(/^#print axioms\s+(\S+)$/gm),m=>m[0])));
  ck("own.no_unsafe."+s.module,!/\b(sorry|admit|native_decide|unsafe)\b|^\s*(axiom|constant)\s/m.test(s.full_source));
  ck("own.unconsumed."+s.module,!consumed.has(s.source.git_blob));
  ck("own.outside62."+s.module,!selected.has(s.module));
  for(const a of s.audit_records){const d=api.own_declarations.find(d=>d.module===s.module&&d.name===a.name);ck("own.audit.public."+a.qualified_name,!!d&&d.visibility==="public"&&d.kind==="theorem"&&a.expected_printed_name===d.qualified_name&&a.private===false);}
 }
 for(const s of api.whole_sources){ck("whole.pin."+s.module,pin(s.full_source,s.source));ck("whole.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+(\S+)$/gm),m=>m[1])));ck("whole.node."+s.module,!!nodes.get(s.module)&&eq(nodes.get(s.module).source,s.source)&&eq(nodes.get(s.module).imports,s.imports));}
 for(const d of api.own_declarations){const s=whole.get(d.module);ck("own.body."+declKey(d),!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);ck("own.body.pin."+declKey(d),pin(d.full_declaration,d.declaration_identity));ck("own.source."+declKey(d),!!s&&eq(d.source,s.source));ck("own.type.prefix."+declKey(d),d.full_declaration.startsWith(d.full_type));if(d.kind==="theorem"){const m=/\s*:=\s*by\b/.exec(d.full_declaration);ck("own.full_type."+declKey(d),!!m&&d.full_type===d.full_declaration.slice(0,m.index).trimEnd());}}
 ck("retained.unique1481",ret.size===1481&&ret.size===api.retained_defining_contracts.length);
 for(const b of baseline.retained_contracts){const d=ret.get(b.module+"|"+b.qualified_name),s=whole.get(b.module);ck("retained.present."+b.module+"|"+b.qualified_name,!!d);if(!d)continue;ck("retained.metadata."+declKey(d),pin(JSON.stringify(d),b.metadata));ck("retained.type."+declKey(d),pin(d.full_type,b.full_type));ck("retained.body."+declKey(d),pin(d.full_declaration,b.full_declaration));ck("retained.full_source."+declKey(d),!!s&&s.full_source.includes(d.full_declaration));ck("retained.source."+declKey(d),!!s&&eq(d.source,s.source));}
 for(const b of baseline.whole_sources){const s=whole.get(b.module);ck("parent.whole."+b.module,!!s&&eq(s.source,b.source)&&eq(s.imports,b.imports));}
 for(const d of api.direct_contracts)ck("direct.complete."+declKey(d),eq(d,ret.get(declKey(d))));
 for(const b of api.direct_private_helper_bindings){const s=whole.get(b.binding_module),t=whole.get(b.target_module),l=ownDecl.get(declKey(b.local_declaration));ck("alias.local."+b.alias,eq(l,b.local_declaration)&&l?.full_declaration.includes(b.alias));ck("alias.binding."+b.alias,!!s&&s.full_source.includes(b.full_binding)&&eq(s.source,b.binding_source));ck("alias.target."+b.alias,!!t&&eq(t.source,b.target_source)&&t.full_source.includes(b.target_declaration.full_declaration));ck("alias.type."+b.alias,eq(ret.get(declKey(b.target_declaration)),b.target_declaration));ck("alias.private."+b.alias,b.target_declaration.visibility==="private"&&b.full_binding.includes("`"+b.target_module)&&b.full_binding.includes("`"+b.target_qualified_name));}
 const expectedEdges=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
 ck("graph.edges.exact",eq(expectedEdges,api.current_boundary.edges));ck("graph.nodes614",nodes.size===614&&nodes.size===api.current_boundary.nodes.length);ck("graph.project1282",expectedEdges.filter(e=>e.kind==="project").length===1282);ck("graph.sdk31",expectedEdges.filter(e=>e.kind==="sdk").length===31);
 const pos=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i])),status={};
 for(const n of nodes.values()){status[n.status]=(status[n.status]||0)+1;for(const imp of n.imports)ck("import."+n.module+"->"+imp,imp==="Lean"||imp==="Std"||nodes.has(imp)&&pos.get(imp)<pos.get(n.module));
  if(n.status==="ACCEPTED1073_RESTORE_ONLY"){const x=reg.get(n.module);ck("accepted.identity."+n.module,!!x&&eq(x.source,n.source)&&eq(x.imports,n.imports)&&eq(x.object,n.accepted_object));ck("accepted.authority."+n.module,n.authority?.git_blob===api.current_boundary.canonical.registry.git_blob);}
  else if(n.status==="FROZEN_NATIVE62_SOURCE_OUTCOME_UNASSESSED"){const x=selected.get(n.module);ck("selected.identity."+n.module,!!x&&eq(x.source,n.source)&&eq(x.imports,n.imports));ck("selected.unconsumed."+n.module,!consumed.has(n.source.git_blob));}
  else{ck("outside.unconsumed."+n.module,!consumed.has(n.source.git_blob));ck("outside.unselected."+n.module,!selected.has(n.module));}
 }
 ck("status.counts",eq(status,api.counts.status_counts)&&eq(status,api.current_boundary.status_counts));ck("graph.no_missing",api.current_boundary.missing.length===0);ck("graph.no_cycles",api.current_boundary.cycles.length===0);
 for(const d of [...inverse.new_files,...inverse.historical_author_progression]){ck("inverse.before.pin."+d.after.git_blob,pin(d.full_before,d.before));ck("inverse.after.pin."+d.after.git_blob,pin(d.full_after,d.after));let x=d.full_before,ok=true;for(const o of d.operations){if(x.slice(o.offset_utf16,o.offset_utf16+o.before.length)!==o.before)ok=false;x=x.slice(0,o.offset_utf16)+o.after+x.slice(o.offset_utf16+o.before.length);}ck("inverse.forward."+d.after.git_blob,ok&&x===d.full_after);for(const o of d.inverse_operations){if(x.slice(o.offset_utf16,o.offset_utf16+o.before.length)!==o.before)ok=false;x=x.slice(0,o.offset_utf16)+o.after+x.slice(o.offset_utf16+o.before.length);}ck("inverse.reverse."+d.after.git_blob,ok&&x===d.full_before);}
 const act=api.subjects[1].full_source,pure=api.subjects[0].full_source;
 ck("caller.exact_prefix",act.includes("theorem caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_next_sixth_profile"+api.original_caller.full_binders));
 ck("prior105.same_argument",act.includes("prior : Terminal5TenThreeNineEightSixth.OriginalProfile"));
 ck("retained36.type",act.includes("prior : Terminal5TenThreeNineEightSixth.ReturnEightHistory"));
 ck("same.actual_n",act.includes("have same_n : n0late=n0 := flow.nvalue.trans seed.nvalue.symm"));
 ck("same.actual_L1",act.includes("seed.L1cut.symm.trans selected.2.1"));
 ck("same.actual79",act.includes("LatePrefixBoundary.caps_phase79_inlet")&&act.includes("have length79 : (Q rows base 79).length=width"));
 ck("four.fresh_cuts",["change a.val=H rows base 78 7 at acut","change b.val=H rows base 79 7 at bcut","change c.val=H rows (nextBase base) 0 7 at ccut","change d.val=H rows (nextBase base) 1 6 at dcut"].every(t=>act.includes(t)));
 ck("same.old_cuts",["change H rows base 78 6=(s+H rows base 78 7)/10 at rec78","have rec79 : H rows base 79 6=(t+H rows base 79 7)/10","change H rows (nextBase base) 1 5=(v+H rows (nextBase base) 1 6)/10 at rec1"].every(t=>act.includes(t)));
 ck("width.internal",act.includes("(by have h:=old.width_nine; omega)")&&act.includes("(hw7 : 7≤width)"));
 ck("nine.uses_col_zvalues",act.includes("gate0 im0 fwd.image1 col.zvalues"));
 ck("four.uses_same_fifth",act.includes("old.prior.prior thirteen first.1"));
 ck("one.retains_columns",act.includes("columns:=⟨M2,M3,M4,s2,s3,s4,col⟩"));
 ck("normalizations.exact",pure.includes("simp only [Terminal69FiveSeventhReturnSixth.secondFifth, Nat.zero_mod, Nat.zero_add] at image1")&&pure.includes("simp only [sixth1, Nat.zero_mod, Nat.zero_add] at im0"));
 const failed=checks.filter(c=>!c.ok);return {schema:"P196_R13_NEXT_SIXTH_ONE_AUTHOR_TEXT_CHECKS_V1",status:failed.length?"FINDINGS":"ALL_TEXT_CHECKS_PASS",checks,summary:{checks:checks.length,findings:failed.length},findings:failed,execution:{source:0,provider:0,compiler:0,kernel:0,classifier:0,controller:0,native:0,ref:0},qualification:"Text, identity, schema and source-binding checks only; no Lean elaboration, proof evaluation or finite classifier execution."};
}
