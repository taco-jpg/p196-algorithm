function validatePeer(I,H,extract){
 const C=[],ck=(name,pass,detail=null)=>C.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=p=>JSON.parse(I.files[p]),F=I.files;
 const s=F["RootEightPhaseFortyThreeThreeTrailingPairs.lean"],ins=H.inspectLeanSource(s),M=parse("manifest.json"),D=parse("dependency_bindings.json"),A=parse("api_contracts.json"),R=parse("endpoint_registry.json"),core=parse("accepted607/core607.json"),B=I.binding,actual=I.commit;
 ck("source_fixed_full_identity",H.sha256(s)==="89d47f59385f37cb475d896e4d012e6cf99ee8c09f33ca9ab515c9b070f65c31"&&H.utf8(s).length===13705&&H.gitBlobOfText(s)==="004706e02b2403e4d888966774e12c8fb8afbb45");
 ck("actual_commit",actual.sha==="ae2d6209d92ef9f870f472d776079ea70b43199d"&&actual.commit.tree.sha==="b725f973b3b408c0572f9d1ab7ab3e6d18b68630");
 ck("sole_actual_parent",eq(actual.parents.map(x=>x.sha),["62a0aafca994a9c7b00723b7f01bd09cbdf4b952"]));
 ck("full_author_packet_count",Object.keys(F).length===68&&B.files.length===68&&actual.files.length===68&&M.files.length===67);
 const actualMap=new Map(actual.files.map(x=>[x.filename,x]));let bytes=0;
 for(const r of B.files){
  const t=F[r.path],ar=actualMap.get(B.prefix+"/"+r.path);bytes+=H.utf8(t).length;
  ck("fresh_full_content:"+r.path,H.sha256(t)===r.sha256&&H.utf8(t).length===r.bytes&&H.gitBlobOfText(t)===r.git_blob);
  ck("actual_added_commit_path:"+r.path,!!ar&&ar.status==="added"&&ar.sha===r.git_blob);
 }
 ck("full_total_bytes",bytes===927347&&bytes===B.total_bytes);
 for(const r of M.files)ck("frozen_manifest:"+r.path,H.sha256(F[r.path])===r.sha256&&H.utf8(F[r.path]).length===r.bytes);
 ck("manifest_fixed_pin",H.sha256(F["manifest.json"])==="870cc394c468d088df9c2e50d61256066c5a39af263438bf022cab7fbb34df75"&&H.gitBlobOfText(F["manifest.json"])==="b3169add4d5c5597c6c2c7e5518734304c99360f");
 ck("binding_fixed_pin",H.sha256(I.binding_text)==="6f26f0f54a9cf0787f9b37bc1ee8d8adb711f2ecbed4c1ea79ff7eda206991fe"&&H.gitBlobOfText(I.binding_text)==="96b139ee0b46b825b7e0ac4d129b18ae0c81ed6c");
 const input=parse("input_bindings.json");for(const r of input.files)ck("author_frozen_input:"+r.path,H.sha256(F[r.path])===r.sha256&&H.utf8(F[r.path]).length===r.bytes);
 ck("declared_direct_imports",eq(ins.imports,D.direct_imports)&&eq(ins.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources","Lean.PrivateName"]));
 ck("five_new_bodies",Object.keys(ins.declarations).length===5);
 ck("two_exact_audits",eq(ins.audits,R.endpoints)&&R.endpoints.length===2&&R.proof_bodies===5);
 const headers=parse("complete_headers.json");for(const h of headers){ck("own_header:"+h.name,ins.declarations[h.full_name]?.header===h.full_header);const body=extract(s,h.name,"body").split("\n\n/--")[0].trimEnd();ck("own_complete_body:"+h.name,H.sha256(body)===h.body_sha256);}
 const defs=parse("complete_definitions.json");ck("three_own_definitions",defs.length===3);for(const d of defs)ck("own_definition:"+d.name,extract(s,d.name,"definition")===d.full_text);
 const clean=H.stripLeanCommentsAndStrings(s);
 ck("proof_boundary",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#eval|run_cmd/.test(clean));
 ck("guards_exact",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
 ck("core607_fixed",H.sha256(F["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 const cm=new Map(core.pairs.map(x=>[x.module,x])),sm=new Map(D.sources.map(x=>[x.module,x]));let accepted=0,pending=0;
 ck("24_full_sources",D.sources.length===24);
 for(const r of D.sources){const t=F[r.path],p=cm.get(r.module),si=H.inspectLeanSource(t);
  ck("full_supplier_identity:"+r.module,H.sha256(t)===r.sha256&&H.utf8(t).length===r.utf8_bytes&&H.gitBlobOfText(t)===r.git_blob&&eq(si.imports,r.imports));
  if(r.accepted_tuple){accepted++;ck("exact_accepted607_tuple:"+r.module,eq(p,r.accepted_tuple)&&p.source_sha256===r.sha256&&eq(p.imports,si.imports));}
  else{pending++;ck("explicit_pending_supplier:"+r.module,!p&&r.accepted_tuple===null&&/PENDING/.test(r.status));}
 }
 ck("19_accepted_five_pending",accepted===19&&pending===5);
 ck("52_full_API_contracts",A.length===52);
 for(const a of A){const p=sm.get(a.module),t=F[p.path];ck("API_identity:"+a.module+"."+a.name+":"+a.kind,p.sha256===a.source_sha256&&p.git_blob===a.source_git_blob&&p.status===a.source_status);
  let got=extract(t,a.name,a.kind);if(a.kind==="body")got=got.split("\n\n/--")[0].trimEnd();
  ck("API_full_exact_span:"+a.module+"."+a.name+":"+a.kind,got===a.full_text);
 }
 for(const p of D.pending_parent_reviews){const t=F[p.path],r=JSON.parse(t),subject=r.subject||r.source;ck("full_adopted_pending_peer:"+p.source,H.sha256(t)===p.review_sha256&&/^PASS/.test(r.status)&&[subject.sha256,subject.source_sha256].includes(p.source));}
 ck("five_pending_peers",D.pending_parent_reviews.length===5);
 const prior=F["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeTrailingSources.lean"],ph=extract(prior,"returning_phase43_three_trailing_sources","header"),nh=extract(s,"returning_phase43_three_trailing_pairs","header"),pres=parse("prior_result_preservation.json");
 ck("literal13_to14_statement",nh.replace("returning_phase43_three_trailing_pairs","returning_phase43_three_trailing_sources").replace(" ∧ ThreeTrailingPairsTrace Q","")===ph&&pres.prior_full_header===ph&&pres.current_full_header===nh&&pres.prior_predicates===13&&pres.current_predicates===14);
 ck("literal13_constructor_fields",s.includes("exact ⟨"+pres.prior_constructor_fields.slice(0,9).join(",")+",\n    "+pres.prior_constructor_fields.slice(9).join(",")+",hnew⟩"));
 const raw=extract(s,"phase50_complete_trailing_pairs","header");
 ck("raw_preserves_both_cuts_and_complete50_map",raw.includes("Phase50TrailingSources D X ∧ Phase52TrailingSources J Y ∧\n      phase50SevenResidual X 15=J++[16] ∧")&&!raw.includes("≠[]"));
 ck("physical_preserves_complete52_map",A.find(x=>x.name==="ThreeSameJTrace").full_text.includes("phase52FifteenResidual Y=S++[10]")&&nh.includes("ThreeSameJTrace Q"));
 ck("actual_aligned_prefix_inlet",defs.find(x=>x.name==="Phase50TrailingPairs").full_text.includes("aligned P 0 (p/10)"));
 ck("same_actual_target_prefix_port",defs.find(x=>x.name==="Phase50TrailingPairs").full_text.includes("((j=12 ∧ exitCarry G 0=0) ∨ (j=16 ∧ exitCarry G 0=1))"));
 ck("eight_necessary_rows",(defs.find(x=>x.name==="TrailingPairRows").full_text.match(/\(d=/g)||[]).length===8);
 ck("complete_two_cell_projection",s.includes("(T++[j])++[terminal]")&&s.includes("List.zipWith_append")&&s.includes("(hfactor.symm.trans hmap)"));
 ck("singleton_source_excluded_without_extra_premise",s.includes("have hQne : Q0≠[]")&&s.includes("have hj14 : (14:Nat)=j")&&s.includes("have hjcases : j=12 ∨ j=16"));
 for(const name of ["nonempty_snoc","aligned_snoc"]){const macroName=name==="nonempty_snoc"?"snoc":"aligned_snoc";const literal='macro "ffba_three_trailing_pairs_'+macroName+'" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources\n    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources.'+name+'))';
  ck("exact_private_macro:"+name,s.includes(literal)&&A.some(x=>x.name===name&&x.kind==="header")&&A.some(x=>x.name===name&&x.kind==="body"));}
 const hist=parse("history/prepublication_normalization.json");
 ck("old_fragment_preserved",H.sha256(F["history/unpublished_penultimate_factor_initial.lean.txt"])===hist.old_fragment_sha256&&hist.observed_compiler_failure===false&&hist.whole_module_source_ever_executed===false);
 let frag=F["history/unpublished_penultimate_factor_initial.lean.txt"];for(const [a,b]of I.history_rules){ck("one_history_site:"+a,frag.split(a).length===2);frag=frag.replace(a,b);}
 ck("exact_prepublication_fragment_delta",H.sha256(frag)===hist.current_fragment_sha256&&s.includes(frag));
 const seen=new Set(),todo=ins.imports.slice(),ar=[],pr=[],runtime=[],missing=[];
 while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);if(!n.startsWith("P196.")){runtime.push(n);continue;}const p=cm.get(n),q=sm.get(n);if(p){ar.push(n);todo.push(...p.imports);}else if(q){pr.push(n);todo.push(...q.imports);}else missing.push(n);}
 ck("closed_project_import_graph",missing.length===0&&ar.length===254&&pr.length===5);
 const report=parse("author_report.json"),checks=parse("checks.json");ck("author_data_record_preserved",report.validation.status==="PASS_DATA_ONLY"&&report.validation.checks===278&&H.sha256(F["checks.json"])===report.validation.sha256&&checks.checks_count===278&&checks.checks.every(x=>x.pass));
 ck("author_native_pending",R.status==="SOURCE_ONLY_FULL_PEER_AND_NATIVE_PENDING"&&R.native_owner==="root"&&R.accepted_catalog===607);
 return{schema:"p196-independent-trailing-pairs-data-review/v1",status:C.every(x=>x.pass)?"PASS":"FAIL",checks_count:C.length,checks:C,accepted_suppliers:accepted,pending_suppliers:pending,reachability:{accepted:ar,pending:pr,runtime,missing},native_execution:false,source_execution:false};
}
