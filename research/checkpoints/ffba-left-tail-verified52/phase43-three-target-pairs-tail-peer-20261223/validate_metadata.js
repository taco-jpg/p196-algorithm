function validateTargetPeer(I,H,E){
 const C=[],ck=(name,pass,detail=null)=>C.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),F=I.files,parse=p=>JSON.parse(F[p]);
 const s=F["RootEightPhaseFortyThreeThreeTargetPairs.lean"],ins=H.inspectLeanSource(s),M=parse("manifest.json"),D=parse("dependency_bindings.json"),A=parse("api_contracts.json"),R=parse("endpoint_registry.json"),core=parse("accepted607/core607.json"),B=I.binding,actual=I.commit;
 ck("fixed_source_identity",H.sha256(s)==="5fe6e631ff3f793959a070955af8818da781a83bb29d3f4e4968f76df59a7325"&&H.utf8(s).length===13529&&H.gitBlobOfText(s)==="ddc5db7c056f4ebb7f01a6bb662e3fc9d68376b4");
 ck("actual_author_commit_tree",actual.sha==="0803f25431b9f4bcb4bc903cf99378a0b31f8f0d"&&actual.commit.tree.sha==="ef35d1b7b15a7aad72cc3fa845a0a5c8e5c9bde4");
 ck("actual_sole_parent",eq(actual.parents.map(x=>x.sha),["41b283faed3828d21d23883680c4a4c39a29e999"]));
 ck("complete74_packet",Object.keys(F).length===74&&B.files.length===74&&M.files.length===73&&actual.files.length===74);
 const am=new Map(actual.files.map(x=>[x.filename,x]));let total=0;
 for(const r of B.files){const t=F[r.path],ar=am.get(B.prefix+"/"+r.path);total+=H.utf8(t).length;
  ck("full_blob_identity:"+r.path,H.sha256(t)===r.sha256&&H.utf8(t).length===r.bytes&&H.gitBlobOfText(t)===r.git_blob);
  ck("actual_added_path:"+r.path,!!ar&&ar.status==="added"&&ar.sha===r.git_blob);
 }
 ck("complete_total_bytes",total===1050847&&total===B.total_bytes);
 for(const r of M.files)ck("manifest_member:"+r.path,H.sha256(F[r.path])===r.sha256&&H.utf8(F[r.path]).length===r.bytes&&H.gitBlobOfText(F[r.path])===r.git_blob);
 ck("fixed_manifest",H.sha256(F["manifest.json"])==="99db9f9f00092de09449b2fe510b985442b290151866a93e0ed578f440d40d43"&&H.gitBlobOfText(F["manifest.json"])==="e7c36d800516977cfe70d6eb2eea15ffbb8f863a");
 ck("fixed_binding",H.sha256(I.binding_text)==="5d23097c0b870bb0068e18ef851534926e55959ea6c3ba2d245cf7779844054c"&&H.gitBlobOfText(I.binding_text)==="56d3b1e160cae12677077ba2fecc6fd18f5fef18");
 for(const r of parse("input_bindings.json").files)ck("frozen_author_input:"+r.path,H.sha256(F[r.path])===r.sha256&&H.utf8(F[r.path]).length===r.bytes);
 ck("exact_direct_imports",eq(ins.imports,D.direct_imports)&&eq(ins.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs","P196.UniformCapLeftTailDynamics.DomainCertificate","Lean.PrivateName"]));
 ck("four_bodies_two_endpoints",Object.keys(ins.declarations).length===4&&R.proof_bodies===4&&R.public_endpoints.length===2&&eq(ins.audits,R.public_endpoints));
 for(const r of parse("complete_headers.json")){ck("own_full_header:"+r.name,ins.declarations[r.full_name]?.header===r.full_header);ck("own_full_body:"+r.name,H.sha256(E(s,r.name,"body"))===r.body_sha256);}
 const defs=parse("complete_definitions.json");ck("three_complete_definitions",defs.length===3);
 for(const r of defs)ck("own_definition:"+r.name,E(s,r.name,"definition")===r.full_text);
 ck("unchanged_resource_guards",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(t=>s.includes(t)));
 ck("source_proof_boundary",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#eval|run_cmd/.test(H.stripLeanCommentsAndStrings(s)));
 ck("core607_exact",H.sha256(F["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 const cm=new Map(core.pairs.map(x=>[x.module,x])),sm=new Map(D.sources.map(x=>[x.module,x]));let ac=0,pc=0;
 ck("29_complete_suppliers",D.sources.length===29);
 for(const r of D.sources){const t=F[r.path],si=H.inspectLeanSource(t),q=cm.get(r.module);
  ck("supplier_source:"+r.module,H.sha256(t)===r.sha256&&H.utf8(t).length===r.utf8_bytes&&H.gitBlobOfText(t)===r.git_blob&&eq(si.imports,r.imports));
  if(r.accepted_tuple){ac++;ck("accepted607_tuple:"+r.module,eq(q,r.accepted_tuple)&&q.source_sha256===r.sha256&&eq(q.imports,si.imports));}
  else {pc++;ck("pending_supplier:"+r.module,!q&&r.accepted_tuple===null&&/PENDING/.test(r.status));}
 }
 ck("23_accepted_six_pending",ac===23&&pc===6);
 ck("62_full_API_contracts",A.length===62);
 for(const a of A){const p=sm.get(a.module),t=F[p.path],kind=a.kind==="theorem"||a.kind==="private_body"?"body":a.kind;
  ck("API_identity:"+a.module+"."+a.name+":"+a.kind,p.sha256===a.source_sha256&&p.git_blob===a.source_git_blob&&p.status===a.source_status);
  ck("API_exact_span:"+a.module+"."+a.name+":"+a.kind,E(t,a.name,kind)===a.full_text);
 }
 for(const r of D.pending_parent_reviews){const t=F[r.path],p=JSON.parse(t),sub=p.subject||p.source;
  ck("complete_adopted_peer:"+r.source,H.sha256(t)===r.review_sha256&&/^PASS/.test(p.status)&&[sub.sha256,sub.source_sha256].includes(r.source));
 }
 ck("six_full_pending_peers",D.pending_parent_reviews.length===6);
 const prior=F["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeTrailingPairs.lean"],ph=E(prior,"returning_phase43_three_trailing_pairs","header"),nh=E(s,"returning_phase43_three_target_pairs","header"),pres=parse("prior_result_preservation.json");
 ck("literal14_to15_statement",nh.replace("returning_phase43_three_target_pairs","returning_phase43_three_trailing_pairs").replace(" ∧ ThreeTargetPairsTrace Q","")===ph&&pres.prior_header===ph&&pres.current_header===nh&&pres.prior_predicates===14&&pres.current_predicates===15);
 ck("literal14_constructor_prefix",s.includes("exact ⟨"+pres.prior_constructor+",hnew⟩"));
 ck("same_whole_traces_retained",nh.includes("ThreeSameJTrace Q")&&nh.includes("ThreeTrailingTrace Q")&&nh.includes("ThreeTrailingPairsTrace Q"));
 const raw=E(s,"phase52_complete_target_pairs","header"),def=E(s,"Phase52TargetPairs","definition");
 ck("raw_returns_complete_inputs",raw.includes("Phase52TrailingSources J Y ∧ phase52FifteenResidual Y=S++[10] ∧")&&!raw.includes("≠[]"));
 ck("actual_prefix_inlet",def.includes("aligned H 0 ((g+1)/10)")&&def.includes("a=(g+exitCarry H 0)%10+(g+1)%10"));
 ck("actual_penultimate_port_equation",def.includes("s=(y+(a+exitCarry B 1)/10)%10+(a+(y+1)/10)%10"));
 ck("both_actual_target_ports",def.includes("exitCarry Y 1=0")&&def.includes("exitCarry Y 1=1")&&def.includes("exitCarry Z.reverse 1=0"));
 ck("source_singleton_boundary",s.includes("have hGne : G≠[]")&&s.includes("have hmap' : [11,10]=S++[10]")&&s.includes("have hSsingle : S=[11]")&&s.includes("simpa only [hnil,exitCarry] using hg"));
 ck("target_singleton_boundary",s.includes("have hsdiv : (s+1)/10=1")&&s.includes("have hZne : Z≠[]")&&s.includes("simpa only [hnil,List.reverse_nil,exitCarry] using hZr"));
 ck("prefix_empty_cases_preserved",!def.includes("H≠[]")&&!def.includes("B≠[]")&&def.includes("Z≠[]"));
 const alias='macro "ffba_three_target_pairs_penultimate" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs\n    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingPairs.residual_penultimate_cell))';
 ck("exact_new_private_alias",s.includes(alias)&&A.some(x=>x.name==="residual_penultimate_cell"&&x.kind==="private_body"));
 for(const [name,target]of [["snoc","nonempty_snoc"],["aligned_snoc","aligned_snoc"]])ck("inherited_private_alias:"+name,prior.includes('macro "ffba_three_trailing_pairs_'+name+'" : term =>')&&prior.includes("`UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources."+target));
 const data=F["support/P196/UniformCapLeftTailDynamics/DomainData.lean"],arr=n=>JSON.parse(E(data,n,"definition").split(":=").slice(1).join(":=").trim()),f=arr("forward0"),b=arr("backward0"),dom=parse("accepted_domain_reuse.json");
 ck("accepted_domain_array_lengths",f.length===229&&b.length===229);
 ck("literal_forward_phase53",eq(f[53],[4,5,6,7,8,9,10,11,12,13,14,15])&&eq(dom.forward,f[53]));
 ck("literal_backward_phase53",eq(b[53],[9,10,11,12,13,14,15,16,17,18])&&eq(dom.backward,b[53]));
 ck("literal_admissible_phase53",eq(f[53].filter(x=>b[53].includes(x)),[9,10,11,12,13,14,15])&&eq(dom.admissible,[9,10,11,12,13,14,15])&&dom.phase===53);
 ck("actual_domain_application",s.includes("(⟨0,by decide⟩ : Fin 2) Q h (⟨53,by decide⟩ : Fin 228)")&&s.includes("change (Q 53).getLastD 0∈[9,10,11,12,13,14,15] at hd"));
 ck("same_target_last_transport",s.includes("change ((9::Z0)++[s0]).getLastD 0=s0")&&s.includes("have hlastS : S.getLastD 0=s0"));
 ck("standard_getLastD_concat_body",I.standard_source.includes(I.standard_contract)&&I.standard_contract==="theorem getLastD_concat {a b} {l : List α} : (l ++ [b]).getLastD a = b := by\n  rw [getLastD_eq_getLast?, getLast?_concat]; rfl");
 ck("no_independent_carry_bits",E(s,"preceding_source_rows","header").includes("(haeq : a=(g+c)%10+(g+1)%10) (he : e=(a+t)/10)")&&s.includes("let c := exitCarry H 0")&&s.includes("let t := exitCarry B 1"));
 const seen=new Set(),todo=ins.imports.slice(),ar=[],pr=[],runtime=[],missing=[];
 while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);if(!n.startsWith("P196.")){runtime.push(n);continue;}const p=cm.get(n),q=sm.get(n);if(p){ar.push(n);todo.push(...p.imports);}else if(q){pr.push(n);todo.push(...q.imports);}else missing.push(n);}
 ck("closed_import_graph",missing.length===0&&ar.length===254&&pr.length===6);
 ck("subject_not_accepted",!cm.has(R.module)&&R.accepted_count===607&&/NATIVE_PENDING/.test(R.status)&&R.native_owner==="Root"&&R.peer_owner==="Tail");
 const checks=parse("checks.json");ck("preserved_author_record",checks.status==="PASS_DATA_ONLY"&&checks.checks===332&&checks.passed===332&&checks.failed===0&&checks.results.every(x=>x.pass));
 ck("fresh_readback_record",I.readbacks.length===74&&I.readbacks.every(x=>x.exact));
 return {schema:"p196-independent-target-pairs-data-review/v1",status:C.every(x=>x.pass)?"PASS":"FAIL",checks_count:C.length,checks:C,accepted_suppliers:ac,pending_suppliers:pc,reachability:{accepted:ar,pending:pr,runtime,missing},literal_phase53_domain:{forward:f[53],backward:b[53],admissible:dom.admissible},execution:{source:0,compiler:0,checker:0,object_reads:0,archive_reads:0,scalar_enumeration:0,accepted_replays:0}};
}
