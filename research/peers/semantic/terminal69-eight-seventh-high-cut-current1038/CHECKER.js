function reviewP69Eight(C,H) {
const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
const pin=(name,raw,p)=>{add(name+"_git_format",/^[0-9a-f]{40}$/.test(p.git_blob));add(name+"_bytes",H.utf8ByteLength(raw)===p.bytes);add(name+"_sha256",H.sha256Text(raw)===p.sha256)};
const A=C.api.parsed,I=C.index.parsed,V=C.addition.parsed,P=C.parent.parsed,R0=C.old_registry.parsed,R=C.registry.parsed,L=C.ledger.parsed,N=C.selection.parsed,D=C.record.parsed;
const sources=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(A.current_boundary.nodes.map(x=>[x.module,x])),oldRegistry=new Map(R0.map(x=>[x.module,x])),registry=new Map(R.map(x=>[x.module,x])),native=new Map(N.subjects.map(x=>[x.module,x])),dispositions=new Map(D.dispositions.map(x=>[x.module,x])),parentNodes=new Map(P.current_boundary.nodes.map(x=>[x.module,x])),own=new Set(A.subjects.map(x=>x.module));
const imports=raw=>raw.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/)),options=raw=>raw.split("\n").filter(x=>/^set_option\s/.test(x)),audits=raw=>raw.split("\n").filter(x=>/^#print axioms\s/.test(x));
const indexFile=role=>I.files.find(x=>x.role===role);
for(const[name,x]of Object.entries(C.artifacts)){pin("artifact_"+name,x.raw,x.identity);add("artifact_"+name+"_readback",x.readback===true)}
add("index_api",eq(indexFile("COMPLETE_API").pin,C.api.identity));
add("index_inverse",eq(indexFile("EXACT_NEW_FILE_INVERSE").pin,C.addition.identity));
add("api_inverse",eq(A.whole_addition_inverse,C.addition.identity)&&eq(A.whole_addition_body,V));
add("derivation_embedded_pin",eq(indexFile("DERIVATION").pin,A.derivation));
pin("embedded_derivation",JSON.stringify(A.derivation_body,null,2)+"\n",A.derivation);
add("counts_subjects_own_wholes",A.subjects.length===2&&A.own_declarations.length===33&&A.whole_sources.length===31);
add("counts_contracts_aliases",A.selected_defining_contracts.length===43&&A.retained_defining_contracts.length===393&&A.direct_private_helper_bindings.length===3);
add("whole_module_unique",sources.size===A.whole_sources.length);add("node_module_unique",nodes.size===A.current_boundary.nodes.length);
for(const s of A.whole_sources){
pin(s.module+"_whole",s.full_source,s.source);
add(s.module+"_imports",eq(imports(s.full_source),s.imports));
add(s.module+"_boundary_source",eq(nodes.get(s.module)?.source,s.source));add(s.module+"_boundary_imports",eq(nodes.get(s.module)?.imports,s.imports));
}
for(let i=0;i<2;i++){
const s=A.subjects[i],ix=I.subjects[i],remote=C.own[i];
add(s.module+"_remote_source",s.full_source===remote.raw&&eq(s.source,remote.identity));
add(s.module+"_index",eq(ix,{module:s.module,relative_source:s.relative_source,source:s.source,imports:s.imports,audits:s.audits}));
add(s.module+"_whole_exact",eq(sources.get(s.module),{module:s.module,source:s.source,imports:s.imports,full_source:s.full_source}));
add(s.module+"_imports_exact",eq(s.imports,imports(s.full_source)));add(s.module+"_audits_exact",eq(s.audits,audits(s.full_source)));
add(s.module+"_options_exact",eq(options(s.full_source),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"]));
add(s.module+"_namespace",s.full_source.includes("namespace W20ScalarT240.Terminal69EightSeventhHighCut"));
add(s.module+"_no_shortcut",!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
add(s.module+"_not_selected59",!native.has(s.module));add(s.module+"_not_accepted",!registry.has(s.module));add(s.module+"_unconsumed",!L.consumed_source_ids.includes(s.source.git_blob));
const names=[...s.full_source.matchAll(/^(?:private\s+)?(?:def|abbrev|theorem|structure)\s+([A-Za-z_]\w*)/gm)].map(m=>m[1]);
add(s.module+"_complete_declaration_inventory",eq(A.own_declarations.filter(d=>d.module===s.module).map(d=>d.name),names));
}
add("audits_13_plus_6",A.subjects[0].audits.length===13&&A.subjects[1].audits.length===6&&A.counts.audits===19);
for(const[group,ds]of Object.entries({own:A.own_declarations,selected:A.selected_defining_contracts,retained:A.retained_defining_contracts}))for(let j=0;j<ds.length;j++){
const d=ds[j],s=sources.get(d.module),key=group+"_"+j+"_"+d.qualified_name;
add(key+"_whole_present",!!s);add(key+"_source_identity",!!s&&eq(d.source,s.source));
add(key+"_full_body",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
add(key+"_type_prefix",d.full_declaration.startsWith(d.full_type));
add(key+"_bytes",H.utf8ByteLength(d.full_declaration)===d.declaration_identity.bytes);
add(key+"_sha256",H.sha256Text(d.full_declaration)===d.declaration_identity.sha256);
add(key+"_visibility",d.visibility==="private"?/^private\s/.test(d.full_declaration):!/^private\s/.test(d.full_declaration));
add(key+"_virtual_qualification",d.declaration_identity.kind==="VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED");
if(group==="own"){const cut=d.full_declaration.indexOf(":=");add(key+"_type_exact",d.kind==="structure"?d.full_type.trimEnd()===d.full_declaration.trimEnd():cut>=0&&d.full_type.trimEnd()===d.full_declaration.slice(0,cut).trimEnd())}
}
for(const b of A.direct_private_helper_bindings){
const bs=sources.get(b.binding_module),ts=sources.get(b.target_module),us=sources.get(b.use_module);
add(b.alias+"_binding_source",bs&&eq(bs.source,b.binding_source));add(b.alias+"_binding_body",bs?.full_source.includes(b.full_binding));
add(b.alias+"_target_source",ts&&eq(ts.source,b.target_source));add(b.alias+"_target_body",ts?.full_source.includes(b.target_declaration.full_declaration));
add(b.alias+"_private",b.target_declaration.visibility==="private");
add(b.alias+"_mkPrivateName",b.full_binding.includes("\x60"+b.target_module)&&b.full_binding.includes("\x60"+b.target_qualified_name));
add(b.alias+"_local_body",us?.full_source.includes(b.local_declaration.full_declaration));add(b.alias+"_local_source",us&&eq(us.source,b.use_source));
add(b.alias+"_correct_abbrev",b.local_declaration.full_declaration.trim()==="private abbrev "+b.local_alias+" := "+b.alias);
for(const route of[b.import_route,b.target_import_route])for(let j=0;j+1<route.length;j++)add(b.alias+"_route_"+route[j],nodes.get(route[j])?.imports.includes(route[j+1]));
}
const actual=A.subjects[1].full_source,pure=A.subjects[0].full_source,decls=new Map(A.own_declarations.filter(d=>d.module===A.subjects[1].module).map(d=>[d.name,d]));
const names=A.witnesses.prior.map(w=>w.name),nameText=names.join(" ");
add("105_unique_prior",names.length===105&&new Set(names).size===105&&A.witnesses.count===105);
add("105_same_order_types",eq(A.witnesses.prior,A.witnesses.current)&&eq(A.witnesses.prior,P.witnesses.prior));
add("whole_prior_retained",actual.includes("prior : Terminal72EighteenSeventhExcluded.OriginalProfile width rows base "+nameText));
add("prior_same_object",actual.includes("exact ⟨old,columns,width9,high69,old.eight_high71_zero,target72,forward_values⟩"));
add("five_old_conditional",eq(A.witnesses.conditional_retained_no18,["p70:Nat","p71:Nat","K69:Fin2","K70:Fin2","K71:Fin2"]));
add("twelve_fresh_conditional",eq(A.witnesses.conditional_new,["s67:Nat","e68:Nat","n68:Nat","r69:Nat","e70:Nat","e71:Nat","J67:Fin2","J68:Fin2","I68:Fin2","J69:Fin2","J70:Fin2","J71:Fin2"])&&A.witnesses.total_conditional_new===12);
const caller=A.caller.unchanged_assumptions.replace(/ :\s*$/,"");
add("same_original_caller",A.caller.unchanged_assumptions===A.caller.previous_unchanged_assumptions&&A.caller.unchanged_assumptions===P.caller.unchanged_assumptions);
const publicNames=["caps_phase57_five_seventeen_four69two_seventh69_eight_high_profile","caps_phase57_five_seventeen_four69two_seventh69_eight_high_values","caps_phase57_five_seventeen_four69two_seventh69_eight_seventh72_fifteen_excluded"];
for(const name of publicNames){const d=decls.get(name);add(name+"_caller",d?.full_type.includes(caller));add(name+"_no_extra_width",d&&!/\(hw\d*\s*:/.test(d.full_type))}
add("main_no_extra_eight",!decls.get(publicNames[0]).full_type.includes("(eight :"));
add("main_return_order",decls.get(publicNames[0]).full_declaration.includes("exact ⟨"+names.join(",")+",profile⟩"));
add("main_obtain_order",decls.get(publicNames[0]).full_declaration.includes("obtain ⟨"+names.join(",")+",old⟩"));
add("conditional_values_eight",decls.get(publicNames[1]).full_type.includes("(eight : (Q rows base 69).getD 6 0=8)"));
add("conditional_fifteen_eight",decls.get(publicNames[2]).full_type.includes("(eight : (Q rows base 69).getD 6 0=8)"));
const fragments=[
["internal_width8","have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight"],
["refined_path","have refined := old.prior.prior"],
["root105_path","have root := refined.prior"],
["nextone_path","have oldNext := root.prior.prior.prior.prior.prior.prior"],
["same_q67","simpa only [refined.seventh67_ten] using root.prior.columns.q67"],
["same_q68","simpa only [refined.seventh68_zero] using root.prior.columns.q68"],
["same_old67","root.prior.columns.acut.symm.trans refined.seventh67_cut_zero"],
["same_old68","K68 root.prior.columns.bcut old67 q67seven q68seven eight"],
["same_old_conditional","obtain ⟨p70,p71,K69,K70,K71,late⟩ := old.eight_columns eight"],
["same_source_fibres","gate67 image67next image68next link68"],
["width9_tail","have tail := caps_scalar_tail width rows hc (base+67) (by omega)"],
["width9_physical_tail","change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail"],
["width9_contradiction","exact False.elim ((scalar67_disjoint base s67 hb svalues) tail)"],
["width_before_ninth","have hw9 : 9≤width := source.width_nine"],
["different68_cuts","rw [←source.J68cut,←I68cut] at link68"],
["same69_cuts","rw [←old.K69cut,←J69cut] at link69"],
["same70_cuts","rw [←old.K70cut,←J70cut] at link70"],
["same71_cuts","rw [←old.K71cut,←J71cut] at link71"],
["same71_zero","have gate71 : (e71+J71.val)/10=0 := link71.symm.trans old.target_zero"],
["lower69_same_row","exact lower69 e68 n68 I68.val evalues ext68.2 (Nat.le_of_lt_succ I68.isLt)"],
["conditional70_row17","have p17 : p70=17 := by simpa only [zero,Nat.add_zero] using old.image69"],
["contradiction_six_witnesses","low_branch_impossible r69 e70 e71 J69.val J70.val J71.val"],
["contradiction_all_links","lower gate69 image69next (image70next zero) gate71"],
["high69_actual","exact col.prior.K69cut.symm.trans col.high69one"],
["p70_actual","col.prior.p70value.symm.trans col.selected.1"],
["p71_actual","col.prior.p71value.symm.trans col.selected.2.1"],
["p72_same_root97","have pvalue := profile.prior.prior.prior.prior.prior.prior.columns.pvalue"],
["p72_actual","pvalue.symm.trans (profile.eight_source72 eight)"],
["fifteen_projection","have value : (Q rows base 72).getD 6 0=17 := values.2.2.2.2.2"]
];
for(const[n,t]of fragments)add("actual_"+n,actual.includes(t));
const forwards=[
{scope:"profile_source_columns",phase:67,source:8,target:8,bit:"J67",width:"hw8"},
{scope:"profile_source_columns",phase:68,source:8,target:7,bit:"J68",width:"hw8"},
{scope:"profile_columns",phase:68,source:9,target:8,bit:"I68",width:"hw9"},
{scope:"profile_columns",phase:69,source:8,target:8,bit:"J69",width:"hw8"},
{scope:"profile_columns",phase:70,source:8,target:8,bit:"J70",width:"hw8"},
{scope:"profile_columns",phase:71,source:8,target:8,bit:"J71",width:"hw8"}
];
for(const f of forwards){const body=decls.get(f.scope).full_declaration;
add("forward_"+f.scope+"_"+f.phase,body.includes("width rows hc base hb "+f.phase+" (by decide) (by decide) "+f.source+" (by decide) "+f.width+" "+f.target+" (by decide)"));
add("cut_"+f.bit,body.includes("change "+f.bit+".val=H rows base "+f.phase+" "+f.source+" at "+f.bit+"cut"));
add("crop_"+f.bit,body.includes("(step "+f.phase+" ((Q rows base "+f.phase+").take "+f.source+") "+f.bit+".val).take "+f.target));
}
for(const[name,t]of[
["link67","(s67+J67.val)/10=0"],["link68_old","K68.val=(e68+J68.val)/10"],["link68_new","J68.val=(n68+I68.val)/10"],
["link69","K69.val=(r69+J69.val)/10"],["link70","K70.val=(e70+J70.val)/10"],["link71","(e71+J71.val)/10=0"]
])add("retained_"+name,actual.includes(t));
add("pure_ninth68_correct",pure.includes("(n+e/10)%10+(e+(n+b)/10)%10"));
add("pure_source_fibres_full",pure.includes("(s=3 ∧ a=1 ∧ e=8 ∧ k=0) ∨\n    (s=8 ∧ a=0 ∧ e=17 ∧ k=1)"));
add("pure_lower69_quotient_bound",pure.includes("have quotient : (n+b)/10=0 ∨ (n+b)/10=1 := by omega"));
add("pure_low_branch_lower",pure.includes("have ub : 14≤u ∧ u≤18 := by omega")&&pure.includes("have lower71 : 13≤v := by omega"));
add("new_file_inverse_two",V.files.length===2&&V.files.every(x=>x.before===null));
for(let j=0;j<2;j++){const f=V.files[j],s=A.subjects[j];
add("inverse_file_"+j,f.path===s.relative_source&&eq(f.after,s.source)&&f.after_text===s.full_source);
add("inverse_operation_"+j,f.forward==="Create only this exact new file in a future authorized source tree."&&f.inverse==="Delete this exact new file; no existing source is edited.");
}
add("inverse_unchanged_parents",eq(V.unchanged_parent_sources,P.subjects.map(s=>({module:s.module,source:s.source}))));
add("whole_parent_plus_two",A.whole_sources.length===P.whole_sources.length+2);
for(const s of P.whole_sources){add(s.module+"_parent_text_exact",sources.get(s.module)?.full_source===s.full_source);add(s.module+"_parent_source_exact",eq(sources.get(s.module)?.source,s.source))}
for(const n of P.current_boundary.nodes){const nn=nodes.get(n.module);add(n.module+"_parent_graph_source",nn&&eq(nn.source,n.source));add(n.module+"_parent_graph_imports",nn&&eq(nn.imports,n.imports))}
add("parent_api_binding",eq(A.parents.no18_api,C.parent.identity));
add("historical_registry_binding",eq(A.baseline.registry,C.old_registry.identity)&&R0.length===1022);
add("historical_ledger_binding",eq(A.baseline.consumption,C.old_ledger.identity)&&C.old_ledger.parsed.count===683);
add("historical_consumed_exact",eq(A.canonical_consumed_source_ids,C.old_ledger.parsed.consumed_source_ids));
add("frozen59_selection_binding",eq(A.baseline.native59_frozen_selection,C.selection.identity));
add("new_registry1038_binding",R.length===1038);
add("new_ledger710_binding",L.count===710&&new Set(L.consumed_source_ids).size===710);
add("canonical_original59_counts",D.counts.selected===74&&D.counts.pass===16&&D.counts.rejected===9&&D.counts.uninvoked===49&&D.counts.unknown===0);
for(const s of A.native59_subjects){const x=native.get(s.module);add(s.module+"_frozen_source",x&&eq(x.source,s.source));add(s.module+"_frozen_imports",x&&eq(x.imports,s.imports));add(s.module+"_frozen_index",x&&x.index===s.index)}
for(const r of A.canonical_registry_projection){const x=oldRegistry.get(r.module);add(r.module+"_old_canonical_source",x&&eq(x.source,r.source));add(r.module+"_old_canonical_imports",x&&eq(x.imports,r.imports))}
const oldCounts={},currentCounts={},outcomes=[];
for(const n of A.current_boundary.nodes){
oldCounts[n.status]=(oldCounts[n.status]||0)+1;
let currentStatus;
if(n.status==="ACCEPTED1022_RESTORE_ONLY"){
const x=oldRegistry.get(n.module),r=registry.get(n.module);
add(n.module+"_historical_accepted",x&&eq(x.source,n.source)&&eq(x.imports,n.imports));
add(n.module+"_retained_accepted1038",r&&eq(r,x));currentStatus="ACCEPTED1038_RESTORE_ONLY";
}else if(n.status==="NATIVE59_ORIGINAL_OUTCOME_UNKNOWN_PENDING_RECONCILIATION"){
const s=native.get(n.module),d=dispositions.get(n.module),r=registry.get(n.module);
add(n.module+"_frozen_selected",s&&eq(s.source,n.source)&&eq(s.imports,n.imports)&&s.index===n.native59_index);
add(n.module+"_canonical_disposition",d&&d.index===n.native59_index&&eq(d.source,n.source));
if(d?.raw_status==="PASS"){currentStatus="ACCEPTED1038_ORIGINAL59_PASS_RESTORE_ONLY";add(n.module+"_new_accepted_object",r&&eq(r.source,n.source)&&eq(r.imports,n.imports)&&eq(r.object,d.object));add(n.module+"_pass_consumed",L.consumed_source_ids.includes(n.source.git_blob));}
else if(d?.raw_status==="REJECTED"){currentStatus="CONSUMED_REJECTED_ORIGINAL59_NO_REPLAY";add(n.module+"_rejected_absent_registry",!r);add(n.module+"_rejected_consumed",L.consumed_source_ids.includes(n.source.git_blob));}
else if(d?.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&d.classification==="EXPLICIT_UNINVOKED"){currentStatus="EXPLICIT_UNINVOKED_ORIGINAL59";add(n.module+"_uninvoked_absent_registry",!r);add(n.module+"_uninvoked_unconsumed",!L.consumed_source_ids.includes(n.source.git_blob));add(n.module+"_uninvoked_receipt_shape",d.invocations===0&&d.receipt===null&&!!d.files["UNINVOKED.json"]);}
else {currentStatus="INVALID";add(n.module+"_known_disposition",false,d?.raw_status)}
outcomes.push({index:n.native59_index,module:n.module,source:n.source,historical_status:n.status,current_status:currentStatus,raw_status:d?.raw_status,receipt:d?.receipt||null,files:d?.files||{},object:d?.object||null});
}else if(n.status==="PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59"){
const p=parentNodes.get(n.module);add(n.module+"_parent_node",p&&eq(p.source,n.source)&&eq(p.imports,n.imports));add(n.module+"_parent_unconsumed",!L.consumed_source_ids.includes(n.source.git_blob)&&!registry.has(n.module)&&!native.has(n.module));currentStatus=n.status;
}else if(n.status==="NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59"){add(n.module+"_own_node",own.has(n.module));currentStatus=n.status;}
else {currentStatus="INVALID";add(n.module+"_known_status",false,n.status)}
currentCounts[currentStatus]=(currentCounts[currentStatus]||0)+1;
for(const m of n.imports)add(n.module+"_import_"+m,m.startsWith("P196.")?nodes.has(m):["Std","Lean"].includes(m));
}
add("historical_boundary_counts",nodes.size===571&&oldCounts.ACCEPTED1022_RESTORE_ONLY===521&&oldCounts.NATIVE59_ORIGINAL_OUTCOME_UNKNOWN_PENDING_RECONCILIATION===38&&oldCounts.PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===10&&oldCounts.NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===2);
add("current_boundary_counts",currentCounts.ACCEPTED1038_RESTORE_ONLY===521&&currentCounts.ACCEPTED1038_ORIGINAL59_PASS_RESTORE_ONLY===8&&currentCounts.CONSUMED_REJECTED_ORIGINAL59_NO_REPLAY===5&&currentCounts.EXPLICIT_UNINVOKED_ORIGINAL59===25&&currentCounts.PARENT_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===10&&currentCounts.NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE59===2);
const project=A.current_boundary.nodes.flatMap(n=>n.imports.filter(m=>m.startsWith("P196.")).map(m=>[n.module,m])),sdk=A.current_boundary.nodes.flatMap(n=>n.imports.filter(m=>!m.startsWith("P196.")).map(m=>[n.module,m]));
add("all_project_edges_exact",project.length===1191&&eq(project.map(JSON.stringify).sort(),A.current_boundary.edges.map(JSON.stringify).sort()));
add("all_project_edges_unique",new Set(project.map(JSON.stringify)).size===1191);
add("all_sdk_edges_pinned_names",sdk.every(e=>["Std","Lean"].includes(e[1])));
const active=new Set(),done=new Set(),cycles=[];
function walk(m){if(active.has(m)){cycles.push(m);return}if(done.has(m))return;active.add(m);for(const n of nodes.get(m).imports)if(nodes.has(n))walk(n);active.delete(m);done.add(m)}
for(const n of own)walk(n);
add("complete_graph_reachable",done.size===571&&eq([...done].sort(),[...A.current_boundary.reachable_from_own].sort()));
add("acyclic_no_missing",cycles.length===0&&A.current_boundary.cycles.length===0&&A.current_boundary.missing.length===0);
add("parent_graph_exact_plus_two",nodes.size===P.current_boundary.nodes.length+2&&project.length===P.current_boundary.edges.length+3);
add("new_source_execution_false",Object.values(A.execution).every(v=>v===false));
add("inverse_execution_false",Object.values(V.execution).every(v=>v===false));
for(const b of C.freshBindings){
const n=nodes.get(b.module),d=outcomes.find(x=>x.index===b.original59_index);
add(b.module+"_old_graph_pin",eq(n.source,b.historical_source));
add(b.module+"_rejected_disposition",d.current_status==="CONSUMED_REJECTED_ORIGINAL59_NO_REPLAY"&&d.source.git_blob===b.historical_source.git_blob);
add(b.module+"_fresh_identity",b.current_source.git_blob!==b.historical_source.git_blob&&!L.consumed_source_ids.includes(b.current_source.git_blob));
add(b.module+"_unaccepted",!registry.has(b.module));
}
return{schema:"P196_P69_EIGHT_HIGH_CUT_INDEPENDENT_STATIC_CHECKS_V1",qualification:"Own static text, source hash, full declaration, import, exact caller/cut, metadata and addition checks only. No Lean, proof classifier, finite model, provider, controller, helper, workflow or ref execution.",checks,summary:{checks:checks.length,findings:checks.filter(x=>!x.ok).length,whole_sources:31,own_declarations:33,direct_contracts:43,retained_contracts:393,private_aliases:3,audits:19,prior_witnesses:105,old_conditional_witnesses:5,new_conditional_witnesses:12,modules:571,project_edges:project.length,sdk_edges:sdk.length,all_edges:project.length+sdk.length},findings:checks.filter(x=>!x.ok),historical_status_counts:oldCounts,current_status_counts:currentCounts,original59_prerequisites:outcomes.sort((a,b)=>a.index-b.index),forward_bindings:forwards};
}
