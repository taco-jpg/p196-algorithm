function checkFiveRefined(A,P,N,I,H,parse){
 const checks=[];const c=(name,ok)=>checks.push({name,ok:!!ok});
 const wm=new Map(A.whole_sources.map(s=>[s.module,s]));
 const nm=new Map(A.current_boundary.nodes.map(n=>[n.module,n]));
 const identity=(s,p)=>{const q=H.textPin(s);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const s of A.whole_sources){c("Whole identity "+s.module,identity(s.full_source,s.source));c("Whole literal imports "+s.module,H.equal([...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),s.imports));}
 for(const d of [...A.own_declarations,...A.retained_defining_contracts]){
  const w=wm.get(d.module);c("Declaration defining source "+d.qualified_name,!!w&&H.equal(w.source,d.source));
  c("Declaration body identity "+d.qualified_name,identity(d.full_declaration,d.declaration_identity));
  c("Declaration body occurrence "+d.qualified_name,!!w&&w.full_source.includes(d.full_declaration.trimEnd()));
 }
 for(const s of A.subjects){const p=parse(s.full_source,s.module,s.source,H);
  c("Own complete declaration inventory "+s.module,H.equal(p.declarations,A.own_declarations.filter(d=>d.module===s.module)));
  c("Own literal audits "+s.module,H.equal(p.audits.map(a=>a.command),s.literal_ordered_audits));
  c("Own literal options "+s.module,H.equal(p.options,s.options));
  c("No proof holes or new axioms "+s.module,!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.full_source));
  for(let i=0;i<s.audits.length;i++){const ar=s.audit_records[i],d=p.declarations.find(d=>d.qualified_name===ar.qualified_name);c("Audit declaration "+s.module+" "+i,!!d&&ar.command===p.audits[i].command);
   const expected=d.visibility==="private"?"_private."+s.module+".0."+d.qualified_name:d.qualified_name;
   c("Exact stdout audit "+s.module+" "+i,s.audits[i]===expected&&ar.expected_printed_name===expected);
  }
 }
 const named=N.subjects.find(s=>s.module===A.subjects[1].module);
 c("Independent private-name qualification",H.equal(named.source,A.subjects[1].source)&&H.equal(named.audits.map(a=>a.expected_printed_name),A.subjects[1].audits));
 for(const e of A.current_boundary.edges)c("Exact import edge "+e.from+" -> "+e.to,nm.get(e.from)?.imports.includes(e.to)&&(e.kind==="sdk"||nm.has(e.to)));
 const order=new Map(A.current_boundary.topological_modules.map((m,i)=>[m,i]));
 for(const e of A.current_boundary.edges.filter(e=>e.kind==="project"))c("Topological edge "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
 c("No missing imports or cycles",A.current_boundary.missing.length===0&&A.current_boundary.cycles.length===0&&order.size===nm.size);
 for(const b of A.direct_private_helper_bindings){
  c("Alias defining body "+b.alias,wm.get(b.binding_module)?.full_source.includes(b.full_binding.trimEnd()));
  c("Alias target body "+b.alias,wm.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration.trimEnd()));
  c("Alias exact local binding "+b.alias,b.local_declaration.full_declaration.includes(":= "+b.alias));
  for(const k of ["import_route","target_import_route"]){const r=b[k];c("Alias path start "+b.alias+" "+k,r[0]===A.subjects[1].module);for(let i=1;i<r.length;i++)c("Alias path edge "+b.alias+" "+k+" "+i,nm.get(r[i-1])?.imports.includes(r[i]));}
 }
 for(const f of A.current_binding_overlay.fresh_current_bindings){const n=nm.get(f.module);c("Fresh supplier binding "+f.module,H.equal(n.source,f.current_source)&&H.equal(n.historical_source,f.old_source)&&n.status===f.current_status&&f.current_source.git_blob!==f.old_source.git_blob);}
 c("Original105 witness list",A.witnesses.count===105&&H.equal(A.witnesses.current,P.witnesses.current)&&H.equal(A.witnesses.prior,P.witnesses.current));
 const profile=A.own_declarations.find(d=>d.name==="OriginalProfile");
 const oldProfile=P.own_declarations.find(d=>d.name==="OriginalProfile");
 c("Literal105 profile binders",profile.full_type===oldProfile.full_type);
 for(const end of [A.caller.endpoint,A.caller.port_endpoint,A.caller.profile_endpoint]){
  const d=A.own_declarations.find(d=>d.qualified_name===end);
  c("Literal original public guard "+end,d.full_type.includes(A.caller.unchanged_assumptions+" :"));
 }
 c("Same actual72 coordinate join",A.subjects[1].full_source.includes("have same72 : late72=w72e := late.w72value.trans early.w72value.symm"));
 c("Retained prior value",profile.full_declaration.includes("prior : Terminal69FiveSixSeventhRemaining.OriginalProfile"));
 c("Whole completion old identity",identity(I.full_before,I.before));
 c("Whole completion new identity",identity(I.full_after,I.after)&&I.full_after===A.subjects[1].full_source);
 let forward=I.full_before;
 for(const op of I.operations){c("Completion exact removed segment",forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}
 c("Whole completion forward",forward===I.full_after);
 for(const op of [...I.operations].reverse()){c("Completion exact inverse segment",forward.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);forward=forward.slice(0,op.offset_utf16)+op.before+forward.slice(op.offset_utf16+op.after.length);}
 c("Whole completion inverse",forward===I.full_before);
 c("Actual new coordinates",A.witnesses.new_nat.length===10&&A.witnesses.new_bits.length===10&&A.witnesses.fresh_coordinates.length===10);
 c("Count own44 retained826 whole55",A.own_declarations.length===44&&A.retained_defining_contracts.length===826&&A.whole_sources.length===55);
 c("Count boundary589 project1225 SDK31",nm.size===589&&A.current_boundary.edges.filter(e=>e.kind==="project").length===1225&&A.current_boundary.edges.filter(e=>e.kind==="sdk").length===31);
 c("Audit count24",A.subjects.reduce((n,s)=>n+s.audits.length,0)===24);
 return{schema:"P196_FIVE_REFINED_AUTHOR_STATIC_CHECKS_V1",checks,count:checks.length,findings:checks.filter(x=>!x.ok),scope:"Exact source/API, identity, binder, alias, import, audit-name and completion-inverse comparisons; no Lean elaboration or finite-certificate evaluation.",execution:{lean:0,source:0,provider:0,finite_certificate:0}};
}
