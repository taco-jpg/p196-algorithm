function checkR14Packet(C,H){
 const checks=[];function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=s=>s.replace(/\s+/g," ").trim();
 const wm=new Map(C.whole_sources.map(x=>[x.module,x])),nm=new Map(C.boundary.nodes.map(x=>[x.module,x]));
 const rm=new Map(C.registry.map(x=>[x.module,x])),sm=new Map(C.selection.subjects.map((x,i)=>[x.module,{...x,position:i}]));
 const consumed=new Set(C.ledger.consumed_source_ids),own=C.own_declarations,direct=C.direct_contracts;
 ck("registry-count",C.registry.length===1053);ck("consumption-count",consumed.size===732);
 ck("own-subject-count",C.subjects.length===2);ck("own-audits",C.subjects.reduce((n,s)=>n+s.audits.length,0)===14);
 for(const w of C.whole_sources){
  ck("whole-hash:"+w.module,eq(H.textPin(w.full_source),w.source));
  ck("whole-source-binding:"+w.module,eq(nm.get(w.module)?.source,w.source));
  ck("whole-imports:"+w.module,eq([...w.full_source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),w.imports));
 }
 for(const d of [...own,...direct]){
  const w=wm.get(d.module),key=d.module+":"+d.name;
  ck("contract-full-body:"+key,!!w&&w.full_source.startsWith(d.full_declaration,d.source_start_utf16));
  ck("contract-pin:"+key,!!w&&eq(w.source,d.source));
  ck("contract-identity:"+key,H.textPin(d.full_declaration).git_blob===d.declaration_identity.git_blob);
  ck("contract-type:"+key,d.full_type.trim().length>0&&d.full_declaration.startsWith(d.full_type));
 }
 for(const s of C.subjects){
  ck("subject-hash:"+s.module,eq(H.textPin(s.full_source),s.source));
  ck("subject-unentered:"+s.module,!consumed.has(s.source.git_blob)&&!rm.has(s.module)&&!sm.has(s.module));
  ck("subject-options:"+s.module,eq([...s.full_source.matchAll(/^set_option\s+.*$/gm)].map(x=>x[0]),s.options));
  ck("literal-audits:"+s.module,eq([...s.full_source.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[0]),s.literal_ordered_audits));
  for(const a of s.audit_records){const d=own.find(x=>x.module===s.module&&x.name===a.name);ck("audit-target:"+s.module+":"+a.name,!!d&&d.visibility==="public"&&a.expected_printed_name===d.qualified_name);}
  ck("no-unproved-command:"+s.module,!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(s.full_source));
 }
 for(const n of C.boundary.nodes){
  const r=rm.get(n.module),s=sm.get(n.module);
  if(n.status==="ACCEPTED1053_RESTORE_ONLY"){ck("accepted-binding:"+n.module,!!r&&eq(n.source,r.source)&&eq(n.imports,r.imports));}
  else{ck("pending-not-consumed:"+n.module,!consumed.has(n.source.git_blob));}
  if(n.status==="SELECTED_NATIVE61_ORIGINAL_OUTCOME_UNKNOWN")ck("selected-binding:"+n.module,!!s&&eq(n.source,s.source)&&eq(n.imports,s.imports)&&n.selection_position===s.position);
  for(const i of n.imports)ck("import-closed:"+n.module+":"+i,!i.startsWith("P196.")||nm.has(i));
 }
 ck("boundary-counts",eq(C.boundary.counts,{nodes:591,accepted_restore_only:535,native61_selected_unknown:52,parent_outside_native61:2,own:2,project_edges:1229,sdk_edges:31}));
 ck("no-missing-cycle",C.boundary.missing.length===0&&C.boundary.cycles.length===0);
 const order=new Map(C.boundary.topological_modules.map((x,i)=>[x,i]));
 for(const e of C.boundary.edges.filter(x=>x.kind==="project"))ck("topology:"+e.from+":"+e.to,order.get(e.to)<order.get(e.from));

 const ap=C.subjects.find(x=>x.module.endsWith("Actual")),pp=C.subjects.find(x=>x.module.endsWith("Algebra"));
 const ad=own.filter(x=>x.module===ap.module),get=n=>ad.find(x=>x.name===n);
 const parentOriginal=direct.find(x=>x.module==="P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual"&&x.name==="OriginalProfile");
 ck("same-original-105-type",norm(get("OriginalProfile").full_type)===norm(parentOriginal.full_type));
 ck("original-witness-count",C.parent_witnesses.length===105);
 const args="width rows base "+C.parent_witnesses.map(x=>x.name).join(" ");
 ck("prior-whole-tuple",get("OriginalProfile").full_declaration.includes("prior : Terminal69FiveSeventhColumnRefined.OriginalProfile "+args));
 ck("prior-exact-object",get("profile_original").full_declaration.includes("prior:=old"));
 const caller=get("caps_phase57_five_seventeen_four69two_seventh69_five_fourteen_profile");
 const parentCaller=direct.find(x=>x.name==="caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile");
 const trimCaller=d=>norm(d.full_type.replace(/^theorem\s+\S+/,"theorem CALLER").split(/\n\s*∃/)[0]);
 ck("original-caller-premises",trimCaller(caller)===trimCaller(parentCaller));
 for(const name of C.parent_witnesses.map(x=>x.name))ck("caller-witness:"+name,new RegExp("\\b"+name+"\\b").test(caller.full_type));
 const tail=get("TailProfile").full_declaration,pt=get("profile_tail").full_declaration,po=get("profile_original").full_declaration;
 const fields=["c71cut","e73cut","g75cut","t73value","a73cut","u74value","v75value","p74value","z75value","c75cut","n76value","x76value","a76cut","r77value","x77value","b77cut","r78value","x78value","c78cut","r79value","x79value","d79cut","z0value","x0value","a0cut","y1value","x1value","a1cut","p2value"];
 for(const f of fields){ck("trace-field:"+f,new RegExp("\\n  "+f+" :").test(tail));ck("trace-construction:"+f,new RegExp("\\n    "+f+" :=").test(pt));}
 for(const [bit,row,cut,base]of [["P76",76,7,"base"],["P77",77,6,"base"],["P78",78,6,"base"],["P79",79,6,"base"],["P0",0,6,"(nextBase base)"],["P1",1,5,"(nextBase base)"]]){
  ck("fresh-cut:"+bit,tail.includes(bit+"cut : "+bit+".val=H rows "+base+" "+row+" "+cut));
  ck("fresh-cut-construction:"+bit,pt.includes(bit+"cut := "+bit+"cut"));
 }
 for(const f of ["forward75","forward76","forward77","forward78","forward79","forward0","forward1","link76","link77","link78","link79","link0","link1","image75","image76","image77","image78","image79","image0"]){
  ck("edge-or-link:"+f,new RegExp("\\n  "+f+" :").test(tail));
  ck("edge-or-link-construction:"+f,new RegExp("\\n    "+f+" :=").test(pt));
 }
 for(const text of ["have same72 : late72=w72e := late.w72value.trans early.w72value.symm","root.prior.prior.prior.prior.prior.fifth","old.early_columns five","old.late_columns five","late sixone early.J71cut ht"])ck("same-profile-join:"+text,po.includes(text));
 ck("selected-ten-exact-bits",pt.includes("c71 J73 J74 J75 P76 P77 P78 P79 P0 P1"));
 ck("sixone-same-three-values",pt.includes("p2 z0 y1 J0 J1 J2 J3 J4 A0 A1"));
 ck("full-selected-result-type",own.find(x=>x.name==="selected_of_equations").full_type===C.corrected_pure_contracts.declarations.find(x=>x.name==="selected_of_equations").full_type);
 ck("selected-result-tail-preserved",own.find(x=>x.name==="selected_of_equations").full_type.endsWith("x0:=x0,a0:=E,y1:=y,x1:=x1,a1:=F,p2:=p2}"));
 ck("selected-profile-endpoint",get("OriginalProfile").full_declaration.includes("p2=13 ∧ z0=5 ∧ y1=6 ∧ A0.val=1 ∧ A1.val=1"));
 ck("next-row-endpoint",get("OriginalProfile").full_declaration.includes("(Q rows (nextBase base) 2).take 4=[3,9,15,13]"));

 for(const a of C.aliases){
  const b=wm.get(a.binding_module),t=wm.get(a.target_module);
  ck("alias-local:"+a.local_alias,ap.full_source.includes(a.local_declaration.full_declaration));
  ck("alias-binding:"+a.local_alias,!!b&&b.full_source.includes(a.full_binding)&&eq(b.source,a.binding_source));
  ck("alias-target:"+a.local_alias,!!t&&t.full_source.startsWith(a.target_declaration.full_declaration,a.target_declaration.source_start_utf16)&&eq(t.source,a.target_source));
  ck("alias-private:"+a.local_alias,a.target_declaration.visibility==="private"&&a.full_binding.includes("Lean.mkPrivateNameCore"));
  for(const route of [a.import_route,a.target_import_route])for(let i=1;i<route.length;i++)ck("alias-route:"+a.local_alias+":"+i+":"+route.at(-1),nm.get(route[i-1]).imports.includes(route[i]));
 }
 const inv=C.actual_inverse;let out=C.partial_raw;
 for(const op of inv.operations){ck("inverse-before:"+op.offset_utf16,out.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);out=out.slice(0,op.offset_utf16)+op.after+out.slice(op.offset_utf16+op.before.length);}
 ck("inverse-forward",out===ap.full_source);
 for(const op of [...inv.operations].reverse()){ck("inverse-after:"+op.offset_utf16,out.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);out=out.slice(0,op.offset_utf16)+op.before+out.slice(op.offset_utf16+op.after.length);}
 ck("inverse-backward",out===C.partial_raw);
 ck("addition-whole-source",inv.new_module_addition.whole_source===ap.full_source);
 ck("partial-pin",eq(H.textPin(C.partial_raw),inv.old_partial));
 for(const d of C.parent_overlay.declaration_bindings){
  const w=wm.get(d.module);ck("overlay-contract:"+d.module+":"+d.name,eq(w.source,d.current.source)&&w.full_source.startsWith(d.current.full_declaration,d.current.source_start_utf16));
  ck("overlay-type:"+d.module+":"+d.name,d.historical.full_type===d.current.full_type);
 }
 ck("overlay-exact-two-sources",C.parent_overlay.current_whole_sources.length===2);
 ck("overlay-exact-forty-contracts",C.parent_overlay.declaration_bindings.length===40);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_R14_AUTHOR_STATIC_CHECKS_V1",qualification:"Exact text, identity, interface and dependency checks only. No Lean, source, certificate, diagnostic, provider, controller, workflow or reference execution.",counts:{checks:checks.length,failures:failures.length},failures,checks};
}