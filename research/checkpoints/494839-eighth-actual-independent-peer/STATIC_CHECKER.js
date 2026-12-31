function reviewEighthActual(ctx,H) {
 const out=[]; const dev=[]; const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const equal=(a,b)=>canon(a)===canon(b);
 function ck(id,ok,detail){out.push({id,ok:!!ok,...(ok||detail===undefined?{}:{detail})});}
 function eq(id,a,b){ck(id,equal(a,b),{actual:a,expected:b});}
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const norm=x=>x.replace(/\s+/g," ").trim();
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const A=ctx.api,I=ctx.index,V=ctx.inverse,O=ctx.overlay,B=A.current_boundary;
 const S=A.subjects.find(s=>s.role==="Actual"||s.role==="ACTUAL"),P=A.subjects.find(s=>s.role==="PURE");
 ck("subjects.exact_two",A.subjects.length===2);
 eq("actual.identity",pin(S.source),pin(H.textPin(ctx.actual)));
 eq("pure.identity",pin(P.source),pin(H.textPin(ctx.pure)));
 eq("actual.full_source",S.full_source,ctx.actual);
 eq("pure.full_source",P.full_source,ctx.pure);
 const W=new Map(A.whole_sources.map(w=>[w.module,w]));
 eq("whole_sources.unique",W.size,A.whole_sources.length);
 for(const w of A.whole_sources){
  eq("whole.hash."+w.module,pin(H.textPin(w.full_source)),pin(w.source));
  eq("whole.imports."+w.module,imports(w.full_source),w.imports);
 }
 for(const s of A.subjects){
  eq("subject.imports."+s.module,imports(s.full_source),s.imports);
  eq("subject.options."+s.module,[...s.full_source.matchAll(/^set_option .+$/gm)].map(m=>m[0]),s.options);
  const audits=[...s.full_source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>({name:m[1],command:m[0].trim()}));
  eq("subject.audit_order."+s.module,audits,s.audits.map(x=>({name:x.name,command:x.command})));
  eq("subject.audit_descriptors."+s.module,s.audits,s.ordered_audits);
  eq("subject.printed_names."+s.module,s.audits.map(x=>x.expected_output_name),s.expected_printed_names);
  for(const x of s.audits){
   const d=A.own_declarations.find(d=>d.module===s.module&&d.name===x.name);
   ck("subject.audit_public."+s.module+"."+x.name,!!d&&d.visibility==="public");
   eq("subject.audit_qualified."+s.module+"."+x.name,x.expected_output_name,s.namespace+"."+x.name);
  }
 }
 eq("actual.audit_count",S.audits.length,9); eq("pure.reused_audit_count",P.audits.length,16);
 ck("actual.no_proof_holes",!/\b(sorry|admit|native_decide)\b|^axiom\s|^unsafe\s|^run_cmd\s|^#eval\s/m.test(ctx.actual));
 const all=[...A.own_declarations,...A.retained_defining_contracts,...A.direct_defining_contracts];
 const known=new Map(A.whole_sources.map(w=>[w.source.git_blob,w]));
 for(const s of A.subjects)known.set(s.source.git_blob,s);
 function contract(d,id){
  const w=known.get(d.source.git_blob);
  ck(id+".source_present",!!w);
  if(!w)return;
  eq(id+".module",d.module,w.module);
  eq(id+".source_pin",pin(d.source),pin(w.source));
  ck(id+".nonblank",typeof d.full_declaration==="string"&&d.full_declaration.trim().length>3);
  ck(id+".whole_occurrence",w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  eq(id+".whole_identity",pin(H.textPin(d.full_declaration)),pin(d.declaration_identity));
  ck(id+".type_prefix",typeof d.full_type==="string"&&d.full_type.trim().length>3&&d.full_declaration.startsWith(d.full_type));
 }
 all.forEach((d,j)=>contract(d,"contract."+j+"."+d.module+"."+d.name));
 for(const d of A.own_declarations.filter(x=>x.module===S.module)){
  const body=d.full_declaration;
  const k=d.kind==="theorem"?body.indexOf(":= by"):d.kind==="structure"?body.indexOf(" where"):body.indexOf(":=");
  ck("actual.type_delimiter."+d.name,k>=0);
  if(k>=0)eq("actual.full_type."+d.name,d.full_type,body.slice(0,k).trim());
 }
 const N=new Map(B.nodes.map(n=>[n.module,n]));
 eq("graph.node_unique",N.size,B.nodes.length);
 eq("graph.topology_unique",new Set(B.topological_modules).size,B.nodes.length);
 eq("graph.topology_modules",[...B.topological_modules].sort(),[...N.keys()].sort());
 const pos=new Map(B.topological_modules.map((m,i)=>[m,i])); const edges=[];
 const R=new Map(ctx.registry.map(r=>[r.module,r])); const consumed=new Set(ctx.consumption.consumed_source_ids);
 const selected=new Map(ctx.selection.subjects.map(s=>[s.module,s]));
 const uninvoked=new Set(ctx.batch.uninvoked); const stat={};
 for(const n of B.nodes){
  stat[n.status]=(stat[n.status]||0)+1;
  for(const imp of n.imports){
   const sdk=!imp.startsWith("P196.");
   edges.push({from:n.module,to:imp,kind:sdk?"sdk":"project"});
   ck("graph.resolve."+n.module+"."+imp,sdk?B.sdk_modules.includes(imp):N.has(imp));
   if(!sdk)ck("graph.topological."+n.module+"."+imp,pos.get(imp)<pos.get(n.module));
  }
  const whole=W.get(n.module);
  if(whole){eq("graph.whole_pin."+n.module,pin(n.source),pin(whole.source));eq("graph.whole_imports."+n.module,n.imports,whole.imports);}
  if(n.status==="ACCEPTED1093_RESTORE_ONLY"){
   const r=R.get(n.module);ck("accepted.present."+n.module,!!r);
   if(r){eq("accepted.source."+n.module,pin(n.source),pin(r.source));eq("accepted.imports."+n.module,n.imports,r.imports);eq("accepted.object."+n.module,n.accepted_object,r.object);}
  }else{
   ck("pending.not_accepted."+n.module,!R.has(n.module)||R.get(n.module).source.git_blob!==n.source.git_blob);
   ck("pending.not_consumed."+n.module,!consumed.has(n.source.git_blob));
   if(n.status==="ORIGINAL66_EXPLICIT_UNINVOKED"){
    ck("pending.uninvoked_hash."+n.module,uninvoked.has(n.source.git_blob));
    const u=selected.get(n.module);ck("pending.uninvoked_selected."+n.module,!!u);
    if(u){eq("pending.uninvoked_source."+n.module,pin(n.source),pin(u.source));eq("pending.uninvoked_imports."+n.module,n.imports,u.imports);}
   }
   if(n.status==="FRESH_MEASURED_REPAIR_UNINVOKED_ROOT_PEER_CLOSED"){
    const t=selected.get(n.module);ck("pending.selected_repair."+n.module,!!t);
    if(t)eq("pending.repair_source."+n.module,pin(n.source),pin(t.source));
   }
  }
 }
 eq("graph.edges",edges.sort((a,b)=>canon(a).localeCompare(canon(b))),B.edges.slice().sort((a,b)=>canon(a).localeCompare(canon(b))));
 eq("graph.statuses",stat,B.status_counts);eq("graph.counts",B.counts,{project_modules:B.nodes.length,project_edges:edges.filter(e=>e.kind==="project").length,sdk_edges:edges.filter(e=>e.kind==="sdk").length});
 eq("graph.no_missing",B.missing,[]);eq("graph.no_cycles",B.cycles,[]);eq("graph.no_unreachable",B.unreachable,[]);
 const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const imp of N.get(m).imports)if(N.has(imp))walk(imp);}A.subjects.forEach(s=>walk(s.module));
 eq("graph.recomputed_reachable",seen.size,B.nodes.length);
 eq("canonical.registry_count",ctx.registry.length,1093);eq("canonical.consumed_count",consumed.size,786);eq("canonical.ledger_count",ctx.consumption.count,786);
 eq("canonical.registry_pin",pin(B.canonical.registry),pin(ctx.registry_pin));eq("canonical.ledger_pin",pin(B.canonical.consumption),pin(ctx.consumption_pin));
 eq("canonical.overlay",B.canonical,O.canonical);
 eq("batch.selected",ctx.batch.selected_source_count,62);eq("batch.results",ctx.batch.results.length,13);eq("batch.uninvoked",ctx.batch.uninvoked.length,49);
 eq("batch.pass",ctx.batch.results.filter(x=>x.status==="PASS").length,9);
 const own=A.own_declarations.filter(d=>d.module===S.module); const D=new Map(own.map(d=>[d.name,d.full_declaration]));
 const ns=Array.from({length:20},(_,i)=>"N"+(i+5)),nsvals=ns.map(x=>x+".val");
 const depth=s=>s<9?8:s<13?7:s<17?6:s<21?5:4;
 const Rw={5:"row5 w x y z r.val"};
 for(let p=6;p<=25;p++){
  const start=p<=9?5:p<=13?9:p<=17?13:p<=21?17:21;
  Rw[p]="row"+p+" "+(start===5?"w x y z r.val":"("+Rw[start]+")")+" "+Array.from({length:p-start},(_,i)=>"N"+(start+i)+".val").join(" ");
 }
 for(let s=5;s<=24;s++){
  const k=depth(s),n=s%4===0?k-1:k;
  ck("cut.physical."+s,D.get("TransportProfile").includes("cut"+s+" : N"+s+".val=H rows base "+s+" "+k));
  const f="forward"+s+" : (Q rows base "+(s+1)+").take "+n+"= (step "+s+" ((Q rows base "+s+").take "+k+") N"+s+".val).take "+n;
  ck("forward.physical."+s,norm(D.get("TransportProfile")).includes(f));
  const q="q"+(s+1)+" : (Q rows base "+(s+1)+").take "+n+"="+Rw[s+1];
  ck("image.same_row."+s,norm(D.get("TransportProfile")).includes(q));
  const get="obtain ⟨N"+s+",cut"+s+",out"+s+",q"+(s+1)+"⟩ := forward_model width rows hc base hb "+s+" "+k+" "+n+" (by decide) (by decide) hw"+k+" (by decide) ("+Rw[s]+") "+(s===5?"source8":"q"+s)+" len"+s;
  ck("transport.exact_call."+s,norm(D.get("profile_transport")).includes(get));
  ck("transport.output_row."+s,norm(D.get("profile_transport")).includes("change (Q rows base "+(s+1)+").take "+n+"="+Rw[s+1]+" at q"+(s+1)));
 }
 eq("cuts.metadata",A.physical_columns.new_cuts,ns.map((name,j)=>({name,phase:j+5,depth:depth(j+5),type:"Fin 2"})));
 eq("cuts.caller_metadata",A.original_caller.new_conditional_cut_witnesses,A.physical_columns.new_cuts);
 eq("cuts.crops",A.physical_columns.crops,ns.map((_,j)=>({phase:j+5,source_depth:depth(j+5),target_depth:(j+5)%4===0?depth(j+5)-1:depth(j+5)})));
 eq("cuts.same_seams",A.physical_columns.same_seams,[{phase:9,depth:7},{phase:13,depth:6},{phase:17,depth:5},{phase:21,depth:4}]);
 ck("r.same_actual_coordinate",D.get("profile_columns").includes("let r : Fin 19 := ⟨(Q rows base 5).getD 7 0,Nat.lt_succ_of_le ext8.2⟩"));
 ck("r.retained_source7",D.get("profile_columns").includes("old.prior.prior.deep.source"));
 ck("r.extend_same_row",norm(D.get("profile_columns")).includes("actual_extend width rows hc base hb 5 7 (by decide) hw8 [7,10,8,w,x.val,y.val,z.val] source7"));
 ck("profile.prior_same",D.get("profile_columns").includes("{ prior := old, columns := tr, gates := gates, selected := selected }"));
 ck("original.prior_same",D.get("profile_original").includes("prior := old, width_eight := hw8, eighth_columns := columns"));
 ck("original.conditional_old_projection",D.get("profile_original").includes("old.refined_columns six seven eight height75 nine"));
 const witness="m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66".split(" ");
 eq("original.all105_count",witness.length,105);eq("original.all105_order",A.original_caller.ordered_witnesses,witness);
 ck("original.prior_exact105",norm(D.get("OriginalProfile")).includes("prior : Terminal5TenEightSeventhRefined.OriginalProfile width rows base "+witness.join(" ")));
 const parent=A.original_caller.prior_structure.full_declaration;
 const binder=t=>t.slice(t.indexOf("(m y"),t.indexOf(" : Prop where")).trim();
 eq("original.binder_unchanged",binder(D.get("OriginalProfile")),binder(parent));
 const oldcuts="A B C D E F G J K L M N O P R S a b c d e f".split(" ").concat(Array.from({length:16},(_,i)=>"L"+(i+5)));
 eq("original.old38cuts",A.original_caller.retained_all_conditional_cuts,oldcuts);
 ck("original.old38_in_current",norm(D.get("EighthProfile")).includes("prior : Terminal5TenEightSeventhRefined.SeventhProfile width rows base w x y z "+oldcuts.join(" ")));
 for(const name of ["profile_original","caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values_profile","caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values"])ck("width.generic8."+name,D.get(name).includes("(hw8 : 8≤width)"));
 const cons=D.get("construction_eighth_refined_profiles");
 ck("width.construction23",cons.includes("23≤width ∧ capsB width rows=true"));
 ck("width.construction_destruct",cons.includes("obtain ⟨width,rows,hw23,hc⟩ := construction"));
 ck("width.construction_derived8",cons.includes("have hw8 : 8≤width := Nat.le_trans (by decide) hw23"));
 const expectedVals="def RefinedValues (w x y : Nat) : Prop := (w=6 ∧ x=1 ∧ y∈[4,9,13,14,18]) ∨ (w=6 ∧ x=6 ∧ y∈[3,4,8]) ∨ (w=7 ∧ x=1 ∧ y∈[0,2,3,5,7,8]) ∨ (w=7 ∧ x=5 ∧ y∈[10,12,13,15,17,18])";
 eq("values.exact20_relation",norm(D.get("RefinedValues")),expectedVals);
 for(const name of ["six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"])ck("values.uses_closed_pure."+name,D.get("profile_values").includes(name+" y z r"));
 for(const name of ["Terminal5TenEightSevenTwo.caps_late_head_prefixes","Terminal17Backward.caps_phase19_common_future","Terminal11SixFourth.caps_phase11_six_fourth_bound","Terminal21RigidFuture.caps_phase21_to24_rigid","Terminal25TwoValues.caps_phase25_two_values","Terminal25WidthBoundary.caps_phase25_third_prefix"])ck("gates.actual_supplier."+name,D.get("profile_gates").includes(name));
 ck("gates.same_third_values",D.get("profile_columns").includes("tr old.prior.prior.prior_values"));
 ck("forward.accepted_exact",D.get("forward_model").includes("ActualPrefixForward.caps_forward_prefix"));
 ck("forward.full_image_length",norm(D.get("forward_model")).includes("have image_length : (step s model c.val).length=n := by rw [step_length,len] exact hn.symm"));
 function route(r,id){for(let j=0;j+1<r.length;j++)ck(id+"."+j,N.has(r[j])&&N.get(r[j]).imports.includes(r[j+1]));}
 for(const [j,b] of A.direct_private_helper_bindings.entries()){
  contract(b.local_declaration,"private."+j+".local");contract(b.target_declaration,"private."+j+".target");
  const bw=known.get(b.binding_source.git_blob);
  ck("private.binding_whole."+j,!!bw&&bw.full_source.includes(b.full_binding));
  ck("private.target_module."+j,b.full_binding.includes("\`"+b.target_module));
  ck("private.target_name."+j,b.full_binding.includes("\`"+b.target_qualified_name));
  ck("private.local_alias."+j,b.local_declaration.full_declaration.includes(":= "+b.alias));
  route(b.import_route,"private.import_route."+j);route(b.target_import_route,"private.target_route."+j);
 }
 for(const [j,b]of A.public_alias_bindings.entries()){
  contract(b.local_declaration,"public."+j+".local");contract(b.target_declaration,"public."+j+".target");route(b.import_route,"public.route."+j);
 }
 eq("inverse.after_identity",pin(V.after_source),pin(S.source));eq("inverse.whole_after",V.after_text,ctx.actual);eq("inverse.addition_before",V.prior_content,null);
 eq("inverse.pure_unchanged",pin(V.unchanged_pure),pin(P.source));eq("inverse.parent_unchanged",pin(V.unchanged_parent),pin(H.textPin(ctx.parent)));
 for(const [j,p]of V.preserved_partials.entries())eq("inverse.partial_hash."+j,pin(H.textPin(p.text)),pin(p.pin));
 for(const [j,e]of V.exact_extensions.entries()){
  const p=V.preserved_partials.find(p=>p.pin.git_blob===e.before.git_blob),q=e.operation,r=q.inverse;
  ck("inverse.before_present."+j,!!p);if(!p)continue;
  eq("inverse.old_span."+j,p.text.slice(q.offset_utf16,q.offset_utf16+q.old_text.length),q.old_text);
  const after=p.text.slice(0,q.offset_utf16)+q.new_text+p.text.slice(q.offset_utf16+q.old_text.length);
  eq("inverse.forward."+j,after,ctx.actual);
  eq("inverse.reverse_span."+j,after.slice(r.offset_utf16,r.offset_utf16+r.old_text.length),r.old_text);
  eq("inverse.reverse."+j,after.slice(0,r.offset_utf16)+r.new_text+after.slice(r.offset_utf16+r.old_text.length),p.text);
 }
 for(const [j,x]of O.source_substitutions.entries()){
  const n=N.get(x.module),w=W.get(x.module);
  eq("overlay.current_node."+j,pin(n.source),pin(x.current_source));
  ck("overlay.current_whole."+j,!!w&&equal(pin(w.source),pin(x.current_source)));
  ck("overlay.old_consumed."+j,consumed.has(x.historical_source.git_blob));
  ck("overlay.new_unconsumed."+j,!consumed.has(x.current_source.git_blob));
  eq("overlay.selected_current."+j,pin(selected.get(x.module).source),pin(x.current_source));
 }
 eq("index.api_pin",pin(I.api),pin(ctx.api_pin));eq("index.counts",I.counts,A.counts);
 eq("index.actual_inverse",pin(I.actual_inverse),pin(ctx.inverse_pin));
 eq("index.work",pin(I.work),pin(ctx.work_pin));
 eq("index.current_overlay",pin(I.current_overlay),pin(ctx.overlay_pin));
 eq("pure.closed_peer",pin(I.independent_pure_peer),pin(ctx.pure_peer_pin));
 const files=ctx.map.files;
 eq("map.path_unique",new Set(files.map(f=>f.path)).size,files.length);
 for(const f of I.files){const m=files.find(x=>x.path===f.path);ck("map.index_member."+f.path,!!m&&equal(pin(m),pin(f)));}
 const failures=out.filter(x=>!x.ok);
 return {schema:"P196_EIGHTH_ACTUAL_INDEPENDENT_STATIC_CHECKS_V1",status:failures.length?"FINDINGS_PENDING_CLASSIFICATION":"PASS_STATIC_SOURCE_ONLY",checks:out,comparison_count:out.length,failures,development:dev,execution:{reviewed_lean:false,certificates:false,providers:false,controllers:false,archives:false,original_logs:false}};
}