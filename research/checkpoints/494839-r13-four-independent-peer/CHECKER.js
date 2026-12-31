function reviewRootR13Four(api,wholeBundle,retainedBundle,closure,inverse,selection,registry,ledger,P){
 const checks=[],check=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(raw,p)=>{const q=P.textPin(raw);return !!p&&q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 const whole=new Map(wholeBundle.sources.map(s=>[s.module,s])),nodes=new Map(closure.nodes.map(n=>[n.module,n])),reg=new Map(registry.map(n=>[n.module,n])),sel=new Map(selection.subjects.map(s=>[s.module,s])),consumed=new Set(ledger.consumed_source_ids);
 const declarations=[...api.own_declarations,...retainedBundle.contracts],decl=new Map(declarations.map(d=>[d.module+"|"+d.name,d]));
 check("canonical1073",registry.length===1073);check("consumed756",ledger.count===756&&consumed.size===756);
 check("own2",api.subjects.length===2);check("own17",api.own_declarations.length===17);
 check("own9audits",api.subjects.reduce((n,s)=>n+s.audits.length,0)===9);
 for(const s of api.subjects){
  check("own.identity."+s.module,pin(s.full_source,s.source));
  check("own.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+(\S+)$/gm),m=>m[1])));
  check("own.options."+s.module,eq(s.options,Array.from(s.full_source.matchAll(/^set_option\s+.*$/gm),m=>m[0])));
  check("own.audits."+s.module,eq(s.literal_ordered_audits,Array.from(s.full_source.matchAll(/^#print axioms\s+(\S+)$/gm),m=>m[1])));
  check("own.pending."+s.module,!consumed.has(s.source.git_blob)&&!reg.has(s.module)&&!sel.has(s.module));
  check("own.no_shortcut."+s.module,!/\bsorry\b|\badmit\b|native_decide|run_tac|#eval|#reduce|decide \+kernel/.test(s.full_source));
  for(const a of s.audit_records){const d=decl.get(s.module+"|"+a.literal);check("audit.public."+a.literal,d?.kind==="theorem"&&d.visibility==="public");check("audit.label."+a.literal,typeof a.expected_stdout_name==="string"&&a.expected_stdout_name===d?.qualified_name&&s.audits[a.order]===a.expected_stdout_name);}
 }
 for(const s of whole.values()){
  check("whole.identity."+s.module,pin(s.full_source,s.source));
  check("whole.node."+s.module,eq(s.source,nodes.get(s.module)?.source));
  check("whole.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+(\S+)$/gm),m=>m[1])));
  check("whole.node_imports."+s.module,eq(s.imports,nodes.get(s.module)?.imports));
 }
 for(const d of declarations){
  const s=whole.get(d.module);check("decl.source."+d.module+"."+d.name,eq(d.source,s?.source));
  check("decl.body."+d.module+"."+d.name,s?.full_source.includes(d.full_declaration));
  check("decl.type."+d.module+"."+d.name,d.full_declaration.startsWith(d.full_type));
  check("decl.identity."+d.module+"."+d.name,pin(d.full_declaration,d.declaration_identity));
 }
 for(const d of api.own_declarations){
  const s=whole.get(d.module);check("own.offset."+d.name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  if(d.kind==="theorem"){const m=/\s*:=\s*by\b/.exec(d.full_declaration);check("own.outer_type."+d.name,!!m&&d.full_type===d.full_declaration.slice(0,m.index).trimEnd());}
 }
 for(const d of api.direct_contracts)check("direct."+d.module+"."+d.name,eq(d,decl.get(d.module+"|"+d.name)));
 for(const b of api.direct_private_helper_bindings){
  check("alias.local."+b.local_alias,api.own_declarations.some(d=>eq(d,b.local_declaration)));
  check("alias.binding."+b.local_alias,whole.get(b.binding_module)?.full_source.includes(b.full_binding));
  check("alias.binding_source."+b.local_alias,eq(b.binding_source,whole.get(b.binding_module)?.source));
  check("alias.target."+b.local_alias,eq(b.target_declaration,decl.get(b.target_module+"|"+b.target_name)));
 }
 check("whole103",whole.size===103);check("retained1417",retainedBundle.contracts.length===1417);
 const expected=closure.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
 check("edges.exact",eq(expected,closure.edges));check("edges.unique",new Set(expected.map(e=>e.from+"|"+e.to)).size===expected.length);
 check("nodes610",nodes.size===610&&nodes.size===closure.nodes.length);
 check("edges1272plus31",expected.filter(e=>e.kind==="project").length===1272&&expected.filter(e=>e.kind==="sdk").length===31);
 const counts={},order=new Map(closure.topological_modules.map((m,i)=>[m,i]));
 for(const n of nodes.values()){
  counts[n.status]=(counts[n.status]||0)+1;
  if(n.status==="ACCEPTED1073_RESTORE_ONLY"){check("accepted.source."+n.module,eq(n.source,reg.get(n.module)?.source));check("accepted.imports."+n.module,eq(n.imports,reg.get(n.module)?.imports));}
  else {check("pending.unconsumed."+n.module,!consumed.has(n.source.git_blob));check("pending.whole."+n.module,eq(n.source,whole.get(n.module)?.source));}
  if(n.status==="FROZEN_NATIVE62_SOURCE_OUTCOME_UNASSESSED"){check("selected.source."+n.module,eq(n.source,sel.get(n.module)?.source));check("selected.imports."+n.module,eq(n.imports,sel.get(n.module)?.imports));}
 }
 check("statuses.exact",eq(counts,closure.status_counts));check("statuses550_54_4_2",counts.ACCEPTED1073_RESTORE_ONLY===550&&counts.FROZEN_NATIVE62_SOURCE_OUTCOME_UNASSESSED===54&&counts.PARENT_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE62===4&&counts.SOURCE_ONLY_OWN_UNCOMPILED_OUTSIDE_NATIVE62===2);
 for(const e of expected){check("edge.closed."+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):nodes.has(e.to));check("edge.order."+e.from+"->"+e.to,e.kind==="sdk"||order.get(e.to)<order.get(e.from));}
 check("closure.no_missing",closure.missing.length===0&&closure.cycles.length===0);
 for(const op of inverse.whole_additions){const s=whole.get(op.module);check("addition."+op.module,op.before_text===""&&op.after_text===s?.full_source&&eq(op.after,s?.source));check("addition.identity."+op.module,pin(op.after_text,op.after));}
 for(const rev of inverse.historical_revisions){
  check("draft.before."+rev.module,pin(rev.before_text,rev.before));check("draft.after."+rev.module,pin(rev.after_text,rev.after));
  let forward=rev.before_text,ok=true;
  for(const op of rev.operations){if(forward.slice(op.offset_utf16,op.offset_utf16+op.old.length)!==op.old)ok=false;forward=forward.slice(0,op.offset_utf16)+op.new+forward.slice(op.offset_utf16+op.old.length);}
  check("draft.forward."+rev.module,ok&&forward===rev.after_text);
  let backward=rev.after_text;ok=true;
  for(const op of [...rev.operations].reverse()){if(backward.slice(op.offset_utf16,op.offset_utf16+op.new.length)!==op.new)ok=false;backward=backward.slice(0,op.offset_utf16)+op.old+backward.slice(op.offset_utf16+op.new.length);}
  check("draft.reverse."+rev.module,ok&&backward===rev.before_text);
 }
 const actual=api.subjects[1].full_source;
 const tokens=["have seed := old.prior.prior.seed","have fwd := old.prior.prior.forward","have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) seed.width_nine","have hnext := nextBase_allowed base hb","have link0 : K0.val=(s0+J0.val)/10 := seed.K0cut.trans rec0","have link1 : L1.val=(s1+J1.val)/10 := seed.L1cut.trans rec1","have link3 : I3.val=(s3+J3.val)/10 := fwd.I3cut.trans rec3","have link4 : I4.val=(s4+J4.val)/10 := fwd.I4cut.trans rec4","(link0.symm.trans kzero) (link1.symm.trans lzero)","(link3.symm.trans cuts.1) (link4.symm.trans cuts.2)","col.prior.prior.prior.forward.xvalue","col.prior thirteen first.1"];
 tokens.forEach((t,i)=>check("same."+i,actual.includes(t)));
 for(let n=0;n<=4;n++)check("fresh.cut."+n,actual.includes("change J"+n+".val=H rows (nextBase base) "+n+" "+(n===0?7:6)+" at J"+n+"cut"));
 check("caller.no_extra",api.original_caller.additional_width_or_carry_premise===false&&api.original_caller.full_type===decl.get(api.subjects[1].module+"|caps_phase57_five_seventeen_four69two_seventh69_five_thirteen_return_eight")?.full_type);
 const tuples=Array.from(actual.matchAll(/obtain ⟨([^⟩]+)⟩ :=/g),m=>m[1].split(",").map(x=>x.trim()));
 check("tuple105",tuples.some(t=>eq(t,[...api.witnesses.old_names,"full"])));check("tuple36",tuples.some(t=>eq(t,[...api.witnesses.conditional_names,"col"])));
 check("crops.exact",eq(api.forward_crops,[[0,7,6],[1,6,6],[2,6,6],[3,6,6],[4,6,5]]));
 check("original105",api.witnesses.old_names.length===105);check("conditional36",api.witnesses.conditional_names.length===36);
 return {schema:"P196_R13_FOUR_INDEPENDENT_TEXT_CHECKS_V1",status:checks.every(c=>c.ok)?"CLOSED_STATIC_ONLY":"FINDINGS",count:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{source:0,provider:0,compiler:0,kernel:0,classifier:0,controller:0,native:0,ref:0}};
}
