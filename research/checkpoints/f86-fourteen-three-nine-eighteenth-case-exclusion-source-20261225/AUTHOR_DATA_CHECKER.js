function verifyEighteenthCasePacket(files,H){
 const hashCache=new Map();
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),J=p=>JSON.parse(files[p]),fp=s=>{if(!hashCache.has(s))hashCache.set(s,H.fingerprint(s));return hashCache.get(s)},same=(a,b)=>H.canon(a)===H.canon(b);
 const types=J("PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json"),source=files[types.source.file],audit=files[types.audit.file],prior=J("authority/PRIOR_COMPLETE_BINDINGS.json"),oldTypes=J("prior/PUBLIC_TYPES.json");
 const oldRows=new Map(prior.rows.map(r=>["prior/"+r.file,r])),bindings=J("BODY_BINDINGS.json"),manifest=J("SOURCE_MANIFEST.json"),rows=new Map(manifest.rows.map(r=>[r.file,r]));
 const idmatch=(p,r)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files[p])[k]===r[k]);
 ck("prior_exact_476_commit",prior.commit==="476fb9f5c6640ba23825a4c68a2bfc815d1fb1cf");
 ck("prior_120_complete_body_identities",oldRows.size===120);
 for(const [p,r]of oldRows){const a=rows.get(p);ck("retained_exact_prior:"+p,!!a&&["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===r[k]));}
 ck("body_map_exclusions",same(bindings.excluded.slice().sort(),["AUTHOR_DATA_CHECKS.json","BODY_BINDINGS.json","SOURCE_MANIFEST.json"]));
 for(const r of bindings.rows){
  if(files[r.file]!==undefined)ck("complete_current_text:"+r.file,idmatch(r.file,r));
  else ck("exact_previous_whole_body_reuse:"+r.file,oldRows.has(r.file)&&["bytes","sha256","git_blob_sha1","mode"].every(k=>oldRows.get(r.file)[k]===r[k]));
  ck("manifest_binding_join:"+r.file,same(rows.get(r.file),r));
 }
 ck("manifest_unique_0644",rows.size===manifest.rows.length&&manifest.rows.every(r=>r.mode==="100644"));
 ck("bindings_unique",new Set(bindings.rows.map(r=>r.file)).size===bindings.rows.length);
 for(const r of manifest.rows){if(["AUTHOR_DATA_CHECKS.json"].includes(r.file))continue;if(files[r.file]!==undefined)ck("manifest_full_body:"+r.file,idmatch(r.file,r));else ck("manifest_exact_old_identity:"+r.file,oldRows.has(r.file)&&["bytes","sha256","git_blob_sha1","mode"].every(k=>oldRows.get(r.file)[k]===r[k]));}
 ck("source_identity",idmatch(types.source.file,types.source));ck("audit_identity",idmatch(types.audit.file,types.audit));
 const end=types.endpoint.split(".").at(-1),st=source.indexOf("theorem "+end)+("theorem "+end).length,at=audit.indexOf("\nexample")+"\nexample".length;
 ck("complete_source_type",source.slice(st,source.indexOf(" := by\n",st))===types.complete_source_type);
 ck("complete_literal_audit_type",audit.slice(at,audit.indexOf(" := by\n",at))===types.complete_literal_audit_type);
 const marker="    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n";
 function extend(t,a){const i=t.indexOf(marker);return t.slice(0,i+marker.length)+"    (\n"+t.slice(i+marker.length)+"\n    ) ∧\n"+a;}
 ck("prior_full_source_retained",types.prior_complete_source_type===oldTypes.complete_source_type&&types.complete_source_type===extend(oldTypes.complete_source_type,types.new_appendix));
 ck("prior_full_literal_audit_retained",types.prior_complete_literal_audit_type===oldTypes.complete_literal_audit_type&&types.complete_literal_audit_type===extend(oldTypes.complete_literal_audit_type,types.new_literal_appendix));
 const head=types.complete_source_type.slice(0,types.complete_source_type.indexOf(" :\n"));let depth=0,start=-1,groups=[];
 for(let i=0;i<head.length;i++){if(head[i]==="("){if(depth===0)start=i;depth++;}else if(head[i]===")"){depth--;if(depth===0)groups.push(head.slice(start,i+1));}}
 const names=groups.map(g=>/^\((\w+)\s*:/.exec(g)?.[1]);
 ck("exact_original17_14",same(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"])&&names.filter(n=>!["t","d","L"].includes(n)).length===14);
 ck("original_five_implications",types.complete_source_type.includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n"+marker));
 const ps=source.indexOf("def SevenNineteenthRows"),db=source.slice(source.indexOf(": Prop :=\n",ps)+": Prop :=\n".length,source.indexOf("\n\nprivate theorem",ps));
 ck("definition_exact",db===types.predicate_definition);
 ck("definition_literal_expansion",types.new_literal_appendix===types.new_appendix.replace(types.predicate_call,types.predicate_literal_expansion)&&!types.complete_literal_audit_type.includes("SevenNineteenthRows"));
 ck("one_endpoint_one_definition",[...source.matchAll(/^theorem /gm)].length===1&&[...source.matchAll(/^def /gm)].length===1);
 ck("no_proof_escape",!(/\b(sorry|admit|native_decide)\b/.test(source))&&!(/^\s*(axiom|unsafe)\b/m.test(source)));
 ck("no_linter_suppression",!(/set_option\s+linter\./.test(source)));
 ck("single_prior_import",same([...source.matchAll(/^import (\S+)/gm)].map(x=>x[1]),[oldTypes.module]));
 ck("single_audit_import",same([...audit.matchAll(/^import (\S+)/gm)].map(x=>x[1]),[types.module]));
 ck("complete_direct_audit_application",audit.includes("  exact "+types.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree")&&!audit.includes("intro t ht d L"));
 const oldSource=files["prior/"+oldTypes.source.file];
 ck("options_unchanged",same([...source.matchAll(/^set_option .+/gm)].map(x=>x[0]),[...oldSource.matchAll(/^set_option .+/gm)].map(x=>x[0])));
 const decls=s=>{const m=[...s.matchAll(/^(?:private )?theorem (\w+)/gm)],o={};m.forEach((x,i)=>{const e=i+1<m.length?m[i+1].index:s.indexOf("\n#print axioms",x.index);o[x[1]]={start:x.index,end:e,text:s.slice(x.index,e)};});return o;};

 const copies=J("EXACT_COPIES.json");ck("35_exact_private_copies",copies.count===35&&copies.copies.length===35);
 for(const r of copies.copies){const p=files[r.provider_file],d=decls(p)[r.name],s=d?.text,i=s?source.indexOf(s):-1;ck("copy_complete_bytes:"+r.name,!!s&&same(fp(s),r.identity)&&i>=0);ck("copy_provider_offsets:"+r.name,!!d&&fp(p.slice(0,d.start)).bytes===r.provider_start_utf8&&fp(p.slice(0,d.end)).bytes===r.provider_end_utf8);ck("copy_current_offsets:"+r.name,i>=0&&fp(source.slice(0,i)).bytes===r.current_start_utf8&&fp(source.slice(0,i+s.length)).bytes===r.current_end_utf8);ck("copy_status:"+r.name,r.private_copy_is_new_proof_text===true);}
 const hs=J("DECLARATION_HEADERS.json");ck("43_theorems_one_definition",hs.theorem_count===43&&hs.definition_count===1&&hs.headers.length===44);
 for(const h of hs.headers){const i=source.indexOf(h.header);ck("exact_declaration_header:"+h.name,i>=0&&same(fp(h.header),h.identity)&&fp(source.slice(0,i)).bytes===h.utf8_start);}
 const apis=J("API_BINDINGS.json"),oldapis=J("prior/API_BINDINGS.json");ck("15_API_headers",apis.count===15&&apis.headers.length===15);
 apis.headers.forEach((a,i)=>{ck("API_header_hash:"+a.name,same(fp(a.header),a.header_identity));const p=files[a.provider_file];if(p!==undefined){const at=p.indexOf(a.header);ck("API_complete_provider:"+a.name,idmatch(a.provider_file,a.provider_identity)&&at>=0&&fp(p.slice(0,at)).bytes===a.provider_utf8_start);}else ck("API_exact_prior_binding:"+a.name,!!oldapis.headers[i]&&same({...a,provider_file:a.provider_file.slice(6)},oldapis.headers[i]));});
 const adm=J("authority/AcceptedNineCorridor_NATIVE_ADMISSION.json"),cs=fp(files["reference/AcceptedNineCorridor.lean.txt"]);
 ck("genuine_Corridor_authority",adm.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM"&&adm.source.sha256===cs.sha256&&adm.source.bytes===cs.bytes&&adm.source.git_blob===cs.git_blob_sha1);
 const ad=J("SOURCE_ADAPTATIONS.json").adaptations,dc=decls(source),dp=decls(oldSource);let inv=dc.actual_grand_three_frame.text;
 for(const r of ad.actual_grand_three_frame.replacements.slice().reverse()){ck("grand_frame_unique_inverse:"+r.before.slice(0,35),inv.split(r.after).length===2);inv=inv.replace(r.after,r.before);}
 inv=inv.replace("private theorem actual_grand_three_frame","private theorem actual_incoming_three_seed");
 ck("grand_frame_full_inverse",inv===dp.actual_incoming_three_seed.text);
 ck("grand_twelve_complete_prefix",dc.incoming_grand_twelve.text===ad.incoming_grand_twelve.current&&dc.incoming_grand_twelve.text.includes("have hP12 : P 12 = 5")&&dc.incoming_grand_twelve.text.includes("exact ⟨hA11, hLow12, hP12⟩"));
 const g=J("EXACT_SOURCE_CLOSURE.json"),og=J("prior/EXACT_SOURCE_CLOSURE.json");
 ck("60_graph_nodes",g.graph.length===60&&g.total_nodes===60);
 ck("97_project_edges",g.graph.reduce((n,r)=>n+r[1].filter(x=>x.startsWith("P196.")).length,0)===97);
 ck("five_Std_edges",g.graph.reduce((n,r)=>n+r[1].filter(x=>x.startsWith("Std")).length,0)===5);
 ck("prior_graph_exact",same(g.graph.slice(0,-1),og.graph));
 ck("current_import_edge",same(g.graph.at(-1),[types.module,[oldTypes.module]]));
 ck("54_accepted_unchanged",g.accepted_records.length===54&&same(g.accepted_records,og.accepted_records)&&same(J("INPUT_BINDINGS.json").accepted_records,og.accepted_records));
 ck("five_pending",g.pending_targets.length===5&&g.pending_dependencies===5);
 const ix=new Map(g.topological_order.map((n,i)=>[n,i]));ck("60_unique_topological_nodes",ix.size===60);
 for(const [n,is]of g.graph)for(const p of is)if(p.startsWith("P196."))ck("dependency_order:"+n+"<-"+p,ix.has(p)&&ix.get(p)<ix.get(n));
 for(const p of g.pending_targets){for(const k of ["source","audit"]){const r=rows.get(p[k+"_file"]);ck("pending_exact_body:"+p.module+":"+k,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(x=>r[x]===p[k][x]));}ck("pending_not_admitted:"+p.module,p.object==null&&p.native_admission==null&&p.object_in_this_packet==null&&p.current_native_admission_in_this_packet==null);}
 const claim=J("SOURCE_OWNERSHIP.json").claim;
 ck("genuine_frozen_source_issuance",claim.taskId==="p196-r64-fourteen-three-nine-eighteenth-case-exclusion-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798331310884&&claim.expiresAt===1798332210884&&claim.resultEventId===null);
 const recovery=J("CURRENT_OWNERSHIP.json"),current=recovery.claim;
 ck("genuine_recovered_fence2_snapshot",current.taskId===claim.taskId&&current.agentNumber===64&&current.owner==="bowen"&&current.fence===2&&current.updatedAt===1798332789547&&current.expiresAt===1798333689547&&current.status==="active"&&current.resultEventId===null);
 ck("historical_fence1_preserved",recovery.historical_file==="SOURCE_OWNERSHIP.json"&&recovery.historical_source_commit==="12569c4e0cd922f5da021dcdd6ce80114672410a"&&scope.ownership_file==="CURRENT_OWNERSHIP.json"&&recovery.is_live_lease_assertion===false);
 ck("uncompiled_no_new_premise",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.new_public_premises===0&&scope.exact_source_scope.new_modules===1&&scope.exact_source_scope.endpoints===1&&scope.current_source_review===null&&scope.current_native_acceptance===null);
 ck("zero_model_native_provider_ref",scope.model_executions===0&&scope.native_executions===0&&scope.original_acquisitions===0&&scope.ref_mutations===0);
 ck("explicit_U19_nine_false_case",source.includes("have hNineImpossible : x = 9 → False")&&source.includes("have hw18 : w = 18")&&source.includes("rw [hc0, hw18] at hwh"));
 ck("same_A_P_witness",source.includes("hAP, hPU, hA1, hA11, hAl12, hP12"));
 ck("internal_V20_join",source.includes("have hV20 : 20 ≤ V")&&source.includes("have hs : A 1 = A 17"));
 ck("same_future_D19_bound",source.includes("exact hsmall 19 (by omega)"));
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");ck("unique_text_recipe",new Set(recipe.files).size===recipe.files.length);for(const p of recipe.files)ck("complete_recipe_text:"+p,typeof files[p]==="string");
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_SOURCE_ONLY_DATA":"PASS_SOURCE_ONLY_DATA",check_count:checks.length,checks,failed,qualification:"Pure text/hash/API/header/full-type/graph/provenance checks only. Retained complete bodies are reused by exact authenticated identity where whole current text is not included in the bounded recipe. No Lean, project helper, model, native proof or original provider execution. Not independent proof approval or native acceptance."};
}
