function validatePairs(i,H,D,def){
 const checks=[],ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail}),s=i.source,ins=H.inspectLeanSource(s),core=JSON.parse(i.core607),ss=Object.values(i.sources);
 ck("fixed_source",H.sha256(s)==="89d47f59385f37cb475d896e4d012e6cf99ee8c09f33ca9ab515c9b070f65c31"&&H.utf8(s).length===13705);
 ck("exact_imports",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources","Lean.PrivateName"]));
 ck("five_bodies_two_audits",Object.keys(ins.declarations).length===5&&ins.audits.length===2);
 for(const a of i.headers){ck("complete_header:"+a.name,ins.declarations[a.full_name]?.header===a.full_header);ck("complete_body:"+a.name,H.sha256(D(s,a.name).split("\n\n/--")[0].trimEnd())===a.body_sha256);}
 ck("three_complete_definitions",i.definitions.length===3&&i.definitions.every(x=>def(s,x.name)===x.full_text));
 ck("guards",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 10000"].every(x=>s.includes(x)));
 ck("no_unproved_or_evaluated_code",!/\b(sorry|admit|axiom|native_decide|unsafe)\b|#eval/.test(s));
 ck("English_comments",!/[\u4e00-\u9fff]/.test(s));
 ck("exact607",H.sha256(i.core607)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 ck("24_complete_suppliers",ss.length===24);let accepted=0,pending=0;
 for(const a of ss){
  ck("supplier_hash:"+a.module,H.sha256(a.text)===a.sha256);
  ck("supplier_bytes:"+a.module,H.utf8(a.text).length===a.utf8_bytes);
  const p=core.pairs.find(x=>x.module===a.module);
  if(a.accepted_tuple){accepted++;ck("accepted_tuple:"+a.module,JSON.stringify(p)===JSON.stringify(a.accepted_tuple)&&p.source_sha256===a.sha256&&JSON.stringify(p.imports)===JSON.stringify(H.inspectLeanSource(a.text).imports));}
  else{pending++;ck("pending_not_accepted:"+a.module,!p&&/PENDING/.test(a.status));}
 }
 ck("19_accepted_5_pending",accepted===19&&pending===5);
 ck("52_complete_API_records",i.apis.length===52);
 for(const a of i.apis){const p=i.sources[a.module];ck("API_source:"+a.module+"."+a.name+":"+a.kind,p.sha256===a.source_sha256&&p.git_blob===a.source_git_blob);ck("API_exact_full_text:"+a.module+"."+a.name+":"+a.kind,p.text.includes(a.full_text));}
 for(const a of i.pending_reviews)ck("full_peer:"+a.source,H.sha256(i.files[a.path])===a.review_sha256&&/PASS/.test(JSON.parse(i.files[a.path]).status||""));
 const prior=Object.values(H.inspectLeanSource(i.parent_source).declarations).find(x=>x.header.startsWith("theorem returning_phase43_three_trailing_sources")).header;
 const current=i.headers.find(x=>x.name==="returning_phase43_three_trailing_pairs").full_header;
 ck("literal13_to14",current.replace("returning_phase43_three_trailing_pairs","returning_phase43_three_trailing_sources").replace(" ∧ ThreeTrailingPairsTrace Q","")===prior);
 ck("complete_two_terminal_factor",s.includes("(T++[j])++[terminal]")&&s.includes("A.reverse.tail.headD 0")&&s.includes("List.zipWith_append"));
 ck("actual_singleton_D_contradiction",s.includes("have hQne : Q0≠[]")&&s.includes("have hj14 : (14:Nat)=j")&&s.includes("have hjcases : j=12 ∨ j=16"));
 ck("true_prefix_inlet",def(s,"Phase50TrailingPairs").includes("aligned P 0 (p/10)"));
 ck("actual_forward_J_prefix_port",def(s,"Phase50TrailingPairs").includes("exitCarry G 0=0")&&def(s,"Phase50TrailingPairs").includes("exitCarry G 0=1"));
 ck("eight_declared_correlated_rows",(def(s,"TrailingPairRows").match(/\(d=/g)||[]).length===8);
 ck("raw_prior_cut_predicates_and_fullmap_saved",s.includes("⟨h50save,h52save,hmap,P,B,G,p,d,a,x,j,"));
 ck("literal_three_physical_tails",def(s,"ThreeTrailingPairsTrace").includes("Phase50TrailingPairs (Q 49).tail (Q 50).tail (Q 51).tail"));
 ck("no_nonempty_prefix_premise",!i.headers.find(x=>x.name==="phase50_complete_trailing_pairs").full_header.includes("≠[]"));
 ck("same_Q_constructor_retained",s.includes("hSeven,hSame,hFollowing,hTrailing,hnew⟩"));
 ck("two_private_reuses_are_full",["nonempty_snoc","aligned_snoc"].every(n=>i.apis.some(x=>x.module.endsWith(".RootEightPhaseFortyThreeThreeTrailingSources")&&x.name===n&&x.kind==="body")));
 const seen=new Set(),todo=[...ins.imports],missing=[],ar=[],pr=[];
 while(todo.length){const m=todo.pop();if(seen.has(m)||!m.startsWith("P196."))continue;seen.add(m);const p=core.pairs.find(x=>x.module===m),u=i.sources[m];if(p){ar.push(m);todo.push(...p.imports);}else if(u){pr.push(m);todo.push(...H.inspectLeanSource(u.text).imports);}else missing.push(m);}
 ck("no_missing_project_import",missing.length===0);
 for(const [p,t]of Object.entries(i.files)){const r=i.input_bindings.find(x=>x.path===p);ck("frozen_input:"+p,!!r&&H.sha256(t)===r.sha256&&H.utf8(t).length===r.bytes);}
 return {schema:"p196-author-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAIL_DATA_ONLY",checks_count:checks.length,checks,accepted_suppliers:accepted,pending_suppliers:pending,reachability:{accepted:ar.length,pending:pr.length,missing},execution:{compiler:0,checker:0,objects:0,archives:0,accepted_replays:0,scalar_enumerations:0,refs:0,data_only:true}};
}
