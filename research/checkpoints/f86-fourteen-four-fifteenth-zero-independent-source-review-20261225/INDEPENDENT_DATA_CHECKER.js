function reviewZeroExclusion(data,H) {
 const {files,rows,candidate}=data,checks=[];
 const C=(id,value)=>checks.push({id,passed:!!value});
 const J=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b);
 const bind=(id,p,r)=>{C(id+".present",typeof files[p]==="string");if(typeof files[p]!=="string")return;const h=H.pins(files[p]);for(const k of ["bytes","sha256","git_blob_sha1"])C(id+"."+k,h[k]===r[k]);if(r.mode)C(id+".mode",r.mode==="100644");};
 C("actual_inventory_unique",rows.length===new Set(rows.map(x=>x.path)).size);
 C("actual_inventory_all_whole_bodies",Object.keys(files).length===rows.length);
 for(const r of rows)bind("whole."+r.path,r.path,r);
 C("actual_packet_tree",H.treeFromFiles(rows).sha===candidate.packet_tree);
 const manifest=J("SOURCE_MANIFEST.json");
 for(const r of manifest.files)bind("manifest."+r.file,r.file,r);
 C("manifest_exact_coverage",manifest.files.length+1===rows.length&&manifest.self_excluded===true);
 const con=J("SOURCE_CONTRACT.json"),pt=J("PUBLIC_TYPES.json"),s=files[con.source.file],a=files[con.audit.file];
 bind("current_source",con.source.file,con.source);bind("current_audit",con.audit.file,con.audit);
 const n=con.endpoint.split(".").pop(),oldn="actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support",oldsp="prior_fifteenth/OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean",oldap="prior_fifteenth/AUDIT_OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean";
 const st=s.slice(s.indexOf("theorem "+n)+("theorem "+n).length,s.indexOf(" := by\n",s.indexOf("theorem "+n)));
 const at=a.slice(a.indexOf("example\n")+7,a.indexOf(" :=\n",a.indexOf("example\n")));
 const os=files[oldsp],oa=files[oldap],ost=os.slice(os.indexOf("theorem "+oldn)+("theorem "+oldn).length,os.indexOf(" := by\n",os.indexOf("theorem "+oldn))),oat=oa.slice(oa.indexOf("example\n")+7,oa.indexOf(" :=\n",oa.indexOf("example\n")));
 const marker="columnSum d L 9 = 17 →\n",tail="\n    ) ∧\n    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →\n      1 ≤ columnSum d L 15)";
 for(const [name,cur,prior] of [["source",st,ost],["audit",at,oat]]) {
  const k=prior.indexOf(marker)+marker.length;
  C(name+".entire_old_conclusion",cur===prior.slice(0,k)+"    (\n"+prior.slice(k)+tail);
  C(name+".initial_LF",cur.startsWith("\n"));
  const cut=prior.indexOf("    columnSum d L 4 = 9 →"),tel=prior.slice(0,cut),branches=prior.slice(cut,k);
  C(name+".original_17_binders",(tel.match(/\([A-Za-z_]\w*\s*:/g)||[]).length===17);
  C(name+".original_14_premise_names",["ht","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"].every(x=>new RegExp("\\("+x+"\\s*:").test(tel)));
  C(name+".five_conclusion_implications",(branches.match(/→/g)||[]).length===5);
  C(name+".telescope_prefix_unchanged",cur.slice(0,cut)===tel);
 }
 C("exact_source_type_record",st===pt.source_type&&st===con.complete_source_type);
 C("exact_literal_audit_record",at===pt.literal_audit_type&&at===con.complete_literal_audit_type);
 C("old_type_records_exact",ost===pt.old_source_type&&oat===pt.old_literal_audit_type);
 C("current_scope",con.original_binders===17&&con.original_premises===14&&con.conclusion_implications===5&&con.new_public_premises===0);
 C("single_public_endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[n]));
 C("one_target_import",eq([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport"]));
 C("audit_one_target_import",eq([...a.matchAll(/^import (\S+)/gm)].map(x=>x[1]),[con.module]));
 C("audit_direct_full_application",a.slice(a.indexOf(" :=\n",a.indexOf("example\n"))).startsWith(" :=\n  "+con.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n"));
 for(const [name,text] of [["source",s],["audit",a]]) {
  for(const x of ["autoImplicit false","Elab.async false","maxRecDepth 1024","maxHeartbeats 8000000"])C(name+".option."+x,text.includes("set_option "+x));
  C(name+".axioms_print_once",(text.match(/^#print axioms /gm)||[]).length===1);
  for(const bad of ["sorry","admit","native_decide","unsafe","axiom"])C(name+".no_token."+bad,!new RegExp("\\b"+bad+"\\b").test(text.replace(/^#print axioms .*$/gm,"")));
  C(name+".no_linter_suppression",!text.includes("set_option linter"));
 }
 const norm=s.replace("private theorem nine_zero_cut (b : Nat) (_hb : b ≤ 1)","private theorem nine_zero_cut (b : Nat) (hb : b ≤ 1)");
 C("full_proof_unchanged_after_optional_private_label",H.pins(norm).sha256==="f8d99cb243431d1c37eb85a8f74c0736bec891e7122cddf6bfb750520bdb02c5");
 const copies=J("COPIED_PRIVATE_SPANS.json").copies,targetBytes=H.utf8(s);
 C("27_exact_copied_declarations",copies.length===27&&new Set(copies.map(x=>x.name)).size===27);
 for(const r of copies) {
  bind("copy_provider."+r.name,r.provider.file,r.provider);
  const b=H.utf8(r.body),p=H.utf8(files[r.provider.file]);
  C("copy_origin_span."+r.name,b.every((v,i)=>p[r.start_utf8+i]===v));
  C("copy_current_span."+r.name,b.every((v,i)=>targetBytes[r.target_utf8_offset+i]===v));
  C("copy_hash."+r.name,H.pins(r.body).sha256===r.sha256);
  C("copy_private."+r.name,new RegExp("^private (?:theorem|def) "+r.name+"\\s").test(r.body));
  C("copy_assembly_text."+r.name,s.includes(r.assembly_text));
 }
 const apis=J("API_BINDINGS.json").headers;C("14_exact_API_headers",apis.length===14);
 for(const r of apis) {
  bind("api_provider."+r.name,r.provider_file,r.provider);
  const p=H.utf8(files[r.provider_file]),h=H.utf8(r.header);
  C("api_span."+r.name,h.every((v,i)=>p[r.utf8_offset+i]===v));
  C("api_name."+r.name,new RegExp("^(?:theorem|def) "+r.name+"\\b").test(r.header));
  C("api_hash."+r.name,H.pins(r.header).sha256===r.header_identity.sha256);
 }
 const reuse=J("EXACT_PRIOR_REUSE.json").rows;C("complete42_prior_packet",reuse.length===42);
 for(const r of reuse)bind("prior_packet."+r.file,r.file,r);
 const accepted=J("ACCEPTED_INPUTS51.json"),oldAccepted=J("prior_fifteenth/authority/accepted_source_inputs51.json");
 C("original_accepted_manifest_bytes",files["ACCEPTED_INPUTS51.json"]===files["prior_fifteenth/authority/accepted_source_inputs51.json"]);
 C("exact51_accepted_records",accepted.imports.length===51&&eq(accepted.imports,oldAccepted.imports));
 for(let i=0;i<accepted.imports.length;i++){const r=accepted.imports[i],o=oldAccepted.imports[i];for(const key of ["module","source","object","imports","trace_sha256","canonical_replay_key"])C("accepted."+r.module+"."+key,eq(r[key],o[key]));}
 const graph=J("EXACT_SOURCE_CLOSURE.json"),oldg=J("prior_fifteenth/EXACT_SOURCE_CLOSURE.json");
 C("exact55_91_5_closure",eq([graph.accepted_inputs,graph.pending_inputs,graph.new_modules,graph.total_nodes,graph.project_edges,graph.standard_edges],[51,3,1,55,91,5]));
 C("exact_old_graph",Object.keys(oldg.graph).every(k=>eq(graph.graph[k],oldg.graph[k])));
 C("one_new_module",Object.keys(graph.graph).length===Object.keys(oldg.graph).length+1);
 C("new_module_only_prior_import",eq(graph.graph[con.module],["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport"]));
 C("full_topological_order",graph.topological_order.length===55&&new Set(graph.topological_order).size===55&&Object.keys(graph.graph).every(k=>graph.topological_order.includes(k)));
 let project=0,standard=0;
 for(const [mod,ds] of Object.entries(graph.graph))for(const dep of ds){if(dep in graph.graph){project++;C("edge."+mod+"<-"+dep,graph.topological_order.indexOf(dep)<graph.topological_order.indexOf(mod));}else{standard++;C("standard_edge."+mod+"<-"+dep,dep.startsWith("Std"));}}
 C("project_edge_count",project===91);C("standard_edge_count",standard===5);
 for(const r of accepted.imports)C("accepted_graph."+r.module,eq(r.imports,graph.graph[r.module]));
 const deps=J("PENDING_DEPENDENCIES.json").dependencies;C("three_historical_pending_dependencies",deps.length===3);
 for(const r of deps){for(const k of ["source","audit","genuine_source_review"])bind("pending."+r.module+"."+k,r[k].file,r[k]);const rv=J(r.genuine_source_review.file);C("pending_status."+r.module,rv.status==="PASS_UNCOMPILED"&&r.object===null&&r.native_acceptance===null);C("pending_review_source."+r.module,rv.source.sha256===r.source.sha256);C("pending_review_audit."+r.module,rv.audit.sha256===r.audit.sha256);}
 const names=["matched_zero_step P W 14 4","matched_zero_step P W 15 0","have hW16 : W = 16","change (6 : Nat) = P 14 at hs","17 ≤ W ∧ U 16 ≤ 10","a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP","have hind : (L + 1) - 11 = L - 10","have hC15Lower : 9 ≤ C 15","have hB15Zero : B 15 = 0","have hB15Nine : B 15 = 9","have hQ16Eighteen : Q U L 16 = 18","have hB16Eight : B 16 = 8","have hC16Bounds : 17 ≤ C 16 ∧ C 16 ≤ 18","have hSmall := hsmall 16"];
 for(let i=0;i<names.length;i++)C("reviewed_proof_join."+i,s.includes(names[i]));
 C("one_actual_incoming_witness",s.includes("hAP hPU hUeight")&&s.includes("hAad hPad hV14 hW16 hGrowA hGrowP hAP hPU"));
 C("full_actual_future_history",s.includes("t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 C("one_global_nine_obstruction",(s.match(/False\.elim \(growth_nine_impossible/g)||[]).length===1);
 C("no_cross_module_private_API",!s.includes("NineteenSupport.growth_nine_impossible")&&!s.includes("Pruning.actual_growing_data"));
 const status=J("FINAL_STATUS.json");
 for(const k of ["native_processes_started","model_evaluations","original_requests","ref_mutations"])C("no_execution."+k,status[k]===0);
 C("source_uncompiled",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.genuine_current_source_review===null);
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL":"PASS_SOURCE_DATA_REVIEW_UNCOMPILED",check_count:checks.length,failed:failed.length,checks};
}

function reviewZeroExclusionChain(data,H) {
 const base=reviewZeroExclusion(data.base,H),f=data.repair.files,b=data.base.files,r=data.repair.rows,ev=data.evidence,checks=[];
 const C=(id,v)=>checks.push({id,passed:!!v}),J=p=>JSON.parse(f[p]),eq=(a,b)=>H.canon(a)===H.canon(b);
 const bind=(id,p,w)=>{const x=H.pins(f[p]);for(const k of ["bytes","sha256","git_blob_sha1"])C(id+"."+k,x[k]===w[k]);C(id+".mode",w.mode==="100644");};
 C("base_2011_checks_pass",base.failed===0&&base.check_count===2011);
 C("current11_whole_bodies",r.length===11&&Object.keys(f).length===11);
 for(const x of r)bind("current."+x.path,x.path,x);
 C("current_packet_tree",H.treeFromFiles(r).sha===data.repair.candidate.packet_tree);
 const d=J("SOURCE_DELTA.json"),c=J("SOURCE_CONTRACT.json"),old=b[c.source.file],now=f[c.source.file];
 C("one_old_span",old.split(d.old).length===2);C("one_new_span",now.split(d.new).length===2);
 C("complete_forward",old.replace(d.old,d.new)===now);C("complete_inverse",now.replace(d.new,d.old)===old);
 C("one_extra_underscore_byte",H.pins(now).bytes===H.pins(old).bytes+1&&d.new===d.old.replace("(hb :","(_hb :"));
 C("exact_source_pin",eq(H.pins(now),{bytes:d.new_source.bytes,sha256:d.new_source.sha256,git_blob_sha1:d.new_source.git_blob_sha1}));
 C("no_observed_native_failure",d.observed_native_failure===false);
 C("whole_audit_unchanged",f[c.audit.file]===b[c.audit.file]);
 C("whole_public_type_record_unchanged",f["PUBLIC_TYPES.json"]===b["PUBLIC_TYPES.json"]);
 C("whole_inherited_closure_unchanged",f["INHERITED_SOURCE_CLOSURE.json"]===b["EXACT_SOURCE_CLOSURE.json"]);
 const oldc=JSON.parse(b["SOURCE_CONTRACT.json"]),mapped=JSON.parse(JSON.stringify(c));mapped.source=oldc.source;
 C("contract_only_source_pin_changed",eq(mapped,oldc));
 const nm=c.endpoint.split(".").pop(),pos=now.indexOf("theorem "+nm),opos=old.indexOf("theorem "+nm);
 C("entire_public_declaration_and_proof_unchanged",pos>=0&&old.slice(opos)===now.slice(pos));
 for(const x of ["complete_source_type","complete_literal_audit_type"])C("exact_type."+x,c[x]===oldc[x]&&c[x].startsWith("\n"));
 C("private_bound_now_named_unused",now.includes("private theorem nine_zero_cut (b : Nat) (_hb : b ≤ 1)"));
 const inherited=J("PRIOR_PACKET_BINDINGS.json");
 C("whole_prior83_map",inherited.rows.length===83&&inherited.commit===data.base.candidate.commit&&inherited.packet_tree===data.base.candidate.packet_tree);
 for(const x of inherited.rows){const y=data.base.rows.find(y=>y.path===x.file);C("old_binding."+x.file,!!y&&["bytes","sha256","git_blob_sha1","mode"].every(k=>x[k]===y[k]));}
 const sm=J("SOURCE_MANIFEST.json");C("current_manifest10plusSelf",sm.rows.length===10&&sm.current_files===11&&sm.self_excluded===true);for(const x of sm.rows)bind("current_manifest."+x.file,x.file,x);
 const resolution=J("CURRENT_RESOLUTION.json");
 C("resolution_current_source",eq(resolution.source,c.source));C("resolution_current_audit",eq(resolution.audit,c.audit));
 C("resolution_scope_unchanged",eq(resolution.scope,{accepted_inputs_at_source_freeze:51,pending_inputs_at_source_freeze:3,target:1,nodes:55,project_edges:91,standard_edges:5}));
 C("resolution_source_only",resolution.status==="SOURCE_ONLY_UNCOMPILED"&&resolution.source_review===null&&resolution.native_acceptance===null);
 for(const [k,v] of Object.entries(resolution.operations))C("current_zero_operation."+k,v===0);
 C("base_raw_parent",ev.base_raw.sha===data.base.candidate.commit&&ev.base_raw.parents.length===1&&ev.base_raw.parents[0].sha==="3a9485e58f77cf0af5d1d14df750aa51076da3e4");
 C("repair_raw_parent",ev.repair_raw.sha===data.repair.candidate.commit&&ev.repair_raw.parents.length===1&&ev.repair_raw.parents[0].sha===data.base.candidate.commit);
 C("base_actual_tree83",ev.base_tree.tree.filter(x=>x.type==="blob").length===83&&!ev.base_tree.truncated);
 for(const x of data.base.rows)C("actual_base_git."+x.path,ev.base_tree.tree.some(y=>y.type==="blob"&&y.path===x.path&&y.sha===x.git_blob_sha1&&y.mode===x.mode&&y.size===x.bytes));
 C("repair_actual_tree11",ev.repair_tree.tree.filter(x=>x.type==="blob").length===11&&!ev.repair_tree.truncated);
 for(const x of r)C("actual_current_git."+x.path,ev.repair_tree.tree.some(y=>y.type==="blob"&&y.path===x.path&&y.sha===x.git_blob_sha1&&y.mode===x.mode&&y.size===x.bytes));
 C("base78_additions",ev.base_delta.length===78&&ev.base_delta.every(x=>x.status==="added"&&x.path.startsWith(data.base.candidate.root+"/")));
 C("current11_additions_only",ev.repair_delta.length===11&&ev.repair_delta.every(x=>x.status==="added"&&x.path.startsWith(data.repair.candidate.root+"/")));
 C("current_source_actual_expected_sha",c.source.sha256==="e93d89917c425f31a7e2419b2b6b39417164224ec877c0c334b12238f7b330cd");
 C("current_audit_actual_expected_sha",c.audit.sha256==="f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a");
 const author=data.author_reproduction;C("full_author1475_actual_exact",author.full.whole_equal===true&&author.full.sha256==="a118495f37d512ef07abeb6ca66d1985022467b1bd91ce4d0e7cf6ea83873876");
 C("bounded_author49_exact_translation",author.repair.check_count===49&&author.repair.failed===0&&author.repair.exact_original_report_records===true);
 const all=[...base.checks.map(x=>({id:"base."+x.id,passed:x.passed})),...checks.map(x=>({id:"current."+x.id,passed:x.passed}))],failed=all.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL":"PASS_UNCOMPILED_SOURCE_REVIEW_DATA",check_count:all.length,failed:failed.length,base_checks:base.check_count,current_checks:checks.length,checks:all};
}
