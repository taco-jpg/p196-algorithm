function verifyOriginalTwoCheckedExitSuccessorsPacket(F,H) {
  const records=[];
  const ck=(id,pass,evidence=null)=>records.push({id,pass:!!pass,evidence});
  const J=p=>JSON.parse(F[p]);
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const pin=(s,p)=>{const f=H.fingerprint(s);return ['bytes','sha256','git_blob_sha1'].every(k=>f[k]===p[k]);};
  const T=J('PUBLIC_TYPES.json'),C=J('PUBLIC_COMPOSITION.json'),A=J('ACTUAL51_APPLICATIONS.json');
  const PT=J('reference/ParentPublicTypes.json'),PC=J('reference/ParentPublicComposition.json'),PA=J('reference/ParentActualHistoryApplications.json');
  const R=J('reference/ParentIndependentSourceReview.json'),RB=J('reference/ParentIndependentSourceReadback.json');
  const AUTH=J('SOURCE_AUTHORITY.json'),SC=J('SOURCE_SCOPE.json'),X=J('EXACT_COPIES.json'),CL=J('EXACT_SOURCE_CLOSURE.json');
  const S=F[T.source.file],AU=F[T.audit.file],RECIPE=J('AUTHOR_DATA_INPUT_RECIPE.json');
  ck('recipe-schema',RECIPE.schema===1);
  ck('recipe-distinct',new Set(RECIPE.inputs.map(x=>x.path)).size===RECIPE.inputs.length);
  for(const x of RECIPE.inputs)ck('input:'+x.path,typeof F[x.path]==='string'&&pin(F[x.path],x),x);
  ck('current-source',pin(S,T.source));ck('current-audit',pin(AU,T.audit));
  ck('parent-source',pin(F['reference/ParentSevenRows49Source.lean.txt'],PT.source));
  ck('parent-audit',pin(F['reference/ParentSevenRows49Audit.lean.txt'],PT.audit));
  ck('parent-review-pin',pin(F[AUTH.parent.independent_copy],AUTH.parent.independent_identity));
  ck('parent-readback-pin',pin(F[AUTH.parent.independent_readback_copy],AUTH.parent.independent_readback_identity));
  ck('parent-review-current',R.candidate.commit==='bedc261621c42c81f912a3485f1ba615e8f24df9'&&AUTH.parent.commit===R.candidate.commit);
  ck('parent-readback-current',RB.candidate.commit===AUTH.parent.independent_review&&RB.candidate.commit==='108238366df73f3e739b191a2aefa374c38cea73');
  ck('parent-full-source-type',R.complete_source_type===PT.full_type);
  ck('parent-full-literal-type',R.complete_literal_audit_type===PT.full_literal_type);
  ck('original-17-binders',T.original_binders===17&&R.original_binders===17);
  ck('original-14-premises',T.original_premises===14&&R.original_premises===14);
  ck('original-five-implications',T.conclusion_implications===5&&R.conclusion_implications===5);
  ck('original-telescope-exact',eq(T.public_telescope,PT.public_telescope));
  ck('original-prefix-exact',C.original_prefix===PC.original_prefix);
  ck('entire-parent-source-result',C.parent_source_goal===PT.full_type.slice(C.original_prefix.length));
  ck('entire-parent-expanded-literal-result',C.parent_literal_goal===PT.full_literal_type.slice(C.original_prefix.length));
  ck('source-literal-expansion-distinct',T.full_type!==T.full_literal_type&&PT.full_type!==PT.full_literal_type);
  ck('source-type-construction',T.full_type===C.original_prefix+'    ('+C.parent_source_goal+') ∧\n    '+C.new_guarded_appendix);
  ck('literal-type-construction',T.full_literal_type===C.original_prefix+'    ('+C.parent_literal_goal+') ∧\n    '+C.new_guarded_appendix);
  ck('type-aliases',T.complete_source_type===T.full_type&&T.complete_literal_audit_type===T.full_literal_type);
  ck('complete-source-type-present',S.includes('theorem '+T.endpoint.split('.').pop()+T.full_type+C.proof));
  ck('complete-expanded-audit-present',AU.includes('example'+T.full_literal_type+' :=\n  '+T.endpoint));
  ck('audit-current-import',AU.startsWith('import '+T.module+'\n'));
  ck('source-direct-imports',S.startsWith('import '+PT.module+'\nimport '+A.suppliers[0].module+'\nimport '+A.suppliers[1].module+'\n'));
  ck('literal-axiom-endpoint',AU.split('#print axioms '+T.endpoint).length===2);
  ck('source-axiom-endpoint',S.split('#print axioms '+T.endpoint.split('.').pop()).length===2);
  ck('no-shortcut',!(/\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b/).test(S));
  ck('no-new-caller-premise',T.new_public_premises===0&&AUTH.new_public_premises===0&&A.caller_premise_delta===0);
  ck('exact-three-private-copies',X.private_count===3&&X.private_rows.length===3&&C.copies.length===3);
  for(const x of X.private_rows){ck('private-pin:'+x.name,pin(x.span,x.pin));ck('private-current:'+x.name,S.split(x.span).length===2);ck('private-parent:'+x.name,F[x.provider].includes(x.span));}
  ck('same-49-derivation',C.exact_49_derivation_span===PC.exact_49_derivation_span&&C.proof.includes(C.exact_49_derivation_span));
  ck('derivation-pin',X.public_derivation.span===C.exact_49_derivation_span&&pin(X.public_derivation.span,X.public_derivation.pin));
  ck('same-witness-list',eq(C.same_witnesses,['a','p','V','W'])&&eq(A.shared_same_witnesses,C.same_witnesses));
  ck('same-witness-elimination',C.proof.includes('obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hColumn49Body⟩ := hExisting'));
  ck('same-witness-introduction',C.proof.includes('refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hColumn49Body, ?_⟩'));
  ck('entire-parent-first-conjunct',C.proof.includes('refine ⟨hPrevious, ?_⟩'));
  ck('exact-four-projections',C.forward26_witness_projection==='hColumn49Body.1.1.1.1'&&C.proof.includes('have hBody := '+C.forward26_witness_projection));
  ck('old-witness-body-preserved',C.new_guarded_appendix.includes('('+C.old_same_witness_body+') ∧\n        '+C.new_conditional_branch));
  ck('parent-appendix-preserved',C.old_guarded_appendix===PC.new_guarded_appendix);
  const core=C.old_guarded_appendix.trim().slice(1,-1).split('∃ (a p : Nat → Nat) (V W : Nat),');
  ck('old-witness-body-exact',core.length===2&&core[1].trim()===C.old_same_witness_body);
  ck('guard-and-witness-prefix-exact',C.new_guarded_appendix.startsWith('('+core[0]+'∃ (a p : Nat → Nat) (V W : Nat),'));
  ck('five-shared-conclusion-guards',C.proof.includes('intro hQ23one hQ24nine hQ25nine hU26nine hU28one'));
  ck('two-branch-guards',C.proof.includes('intro hU29nine')&&C.proof.includes('intro hU29fourteen'));
  ck('common49-count',A.complete_common49.length===49&&C.supplier_argument_prefix.length===49);
  for(let i=0;i<49;i++){
    const x=A.complete_common49[i],p=PA.complete_common49[i];
    ck('same-history-argument-'+(i+1),x.index===i+1&&x.formal===p.formal&&x.actual===C.supplier_argument_prefix[i]&&(i===48?x.actual==='hU26nine':x.actual===p.actual),x);
  }
  ck('previous-nine-common49-exact',eq(X.original_common49_actuals,C.supplier_argument_prefix)&&eq(X.current_common49_actuals,C.supplier_argument_prefix));
  ck('two-suppliers',A.supplier_count===2&&A.suppliers.length===2&&AUTH.suppliers.length===2);
  const ar=C.supplier_argument_prefix;
  const arglines='\n      '+ar.slice(0,6).join(' ')+'\n      '+ar.slice(6,20).join(' ')+'\n      '+ar.slice(20,32).join(' ')+'\n      '+ar.slice(32,38).join(' ')+'\n      '+ar.slice(38).join(' ');
  for(const su of A.suppliers){
    const k=su.key,ss=F[su.source_file],sa=F[su.audit_file],run=J(su.receipt_file),it=J(su.interfaces_file),rb=J('reference/'+k+'_SOURCE_READBACK.json'),pub=J('reference/'+k+'_PUBLICATION_COMPLETE.json');
    ck(k+':authority-alias',eq(su,AUTH.suppliers.find(x=>x.key===k)));
    ck(k+':source-pin',pin(ss,su.source)&&pin(ss,run.source));ck(k+':audit-pin',pin(sa,su.audit)&&pin(sa,run.audit));
    const start=ss.indexOf('theorem '+su.short_endpoint)+('theorem '+su.short_endpoint).length;
    const raw=ss.slice(start,ss.indexOf(':= by',start)).trimEnd();
    ck(k+':source-interface',('theorem '+su.short_endpoint+raw).trim()===su.header.trim());
    ck(k+':literal-audit-interface',k==='nine'?sa.includes(su.literal_header):sa.includes('example '+su.literal_header.replace(/^theorem\s+\S+\s*/,'')));
    ck(k+':interface-metadata',k==='nine'?it.complete_source_header===su.header&&it.complete_expanded_audit_header===su.literal_header:it[su.short_endpoint].header===su.header&&it[su.short_endpoint].literal_audit_header===su.literal_header);
    ck(k+':entire-result',su.literal_header.split(' :\n').slice(1).join(' :\n').trim()===su.literal_result);
    ck(k+':SAME-result-substitution',su.literal_result.replace(/\b(A|P|U)\b/g,n=>({A:'(columnSum a V)',P:'(columnSum p W)',U:'(columnSum d L)'})[n])===su.expanded_result);
    ck(k+':whole-result-retained',C.new_conditional_branch.includes('('+su.expanded_result+')'));
    ck(k+':51-arguments',su.argument_names.length===51);
    for(let i=0;i<49;i++)ck(k+':formal-'+(i+1),su.argument_names[i]===A.complete_common49[i].formal);
    ck(k+':exact-51-call',C.proof.includes('exact '+su.endpoint+arglines+' hU28one '+(k==='nine'?'hU29nine':'hU29fourteen')));
    ck(k+':one-call-no-reproof',C.proof.split(su.endpoint).length===2);
    ck(k+':current-publication',pub.candidate.commit===su.commit&&rb.candidate.commit===su.commit&&pub.candidate.root===su.root);
    ck(k+':complete-readback',pub.readback.commit===su.readback_commit);
    ck(k+':object-identity',eq(su.object,run.object)&&eq(rb.object,run.object));
    ck(k+':saved-status',run.status===(k==='nine'?'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'));
    ck(k+':three-saved-stages',eq(run.stages.map(x=>x.stage),['compile','official_replay','imported_audit']));
    ck(k+':saved-limits',eq(run.limits,{memory_bytes:8589934592,cpu_seconds:60,wall_seconds:60,cpus:1,stack_bytes:67108864}));
    ck(k+':standard-axioms',run.axioms.every(x=>['propext','Classical.choice','Quot.sound'].includes(x)));
    for(const st of run.stages){
      ck(k+':stage:'+st.stage,st.returncode===0&&st.timed_out===false&&st.dependency_objects_unchanged===true&&eq(st.object,run.object));
      ck(k+':log:'+st.stage,k==='nine'?pin(F['reference/'+k+'_'+st.log],st.log_binding):H.fingerprint(F['reference/'+k+'_'+st.log]).sha256===st.log_sha256);
    }
  }
  const su=A.suppliers;
  const branch='(Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →\n          Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 → columnSum d L 28 = 1 →\n          ((columnSum d L 29 = 9 →\n            ('+su[0].expanded_result+')) ∧\n           (columnSum d L 29 = 14 →\n            ('+su[1].expanded_result+'))))';
  ck('exact-complete-guarded-disjunction',C.new_conditional_branch===branch);
  const union=CL.checked_supplier_union;
  ck('three-direct-imports',eq(CL.direct_imports.map(x=>x.module),[PT.module,...su.map(x=>x.module)]));
  ck('checked-supplier-counts',union.per_supplier_including_result.nine===51&&union.per_supplier_including_result.fourteen===59&&union.unique_modules_including_results===84&&union.rows.length===84);
  ck('deduplicated-modules',new Set(union.rows.map(x=>x.module)).size===union.rows.length);
  const maps={nine:J('reference/nine_EXACT_OBJECT_OVERLAY.json').module_path_and_whole_byte_bindings,fourteen:J('reference/fourteen_FIRST_RUN_PREPARATION.json').module_bindings};
  for(const x of union.rows){
    ck('saved-module:'+x.module,x.supplier_roles.every(role=>{const k=role.split(' ')[0];const s=su.find(z=>z.key===k);return role.endsWith(' result')?x.module===s.module&&eq(x.binding,s.object):maps[k].some(y=>y.module===x.module&&eq(y.binding,x.binding)&&x.paths.includes(y.original_path));}));
  }
  ck('native-manifest-pending',CL.current_full_original_native_manifest===null);
  ck('current-scope',SC.owner==='Root468'&&SC.task==='p196-f86-original17-two-checked-exit-successors-attachment'&&SC.fence===1&&SC.scope_event===13481);
  ck('source-only-flags',SC.status==='SOURCE_ONLY_UNCOMPILED'&&T.source_only_uncompiled===true&&AUTH.native_acceptance===false&&AUTH.control_approval===false&&AUTH.new_object===null);
  ck('zero-execution',Object.values(SC.execution).every(x=>x===0));
  const D=J('BOUNDED_EXISTING_ATTACHMENT_SEARCH.json');ck('bounded-fresh-dedup',D.complete_source_audit_files.length===22&&D.hits.length===0&&D.new_Lean_or_finite_runs===0);
  ck('P196-undecided',SC.P196==='UNDECIDED'&&AUTH.P196==='UNDECIDED');
  const failed=records.filter(x=>!x.pass).length;
  return {schema:1,status:failed?'FAIL_SOURCE_DATA':'PASS_SOURCE_ONLY_DATA',source:T.source,audit:T.audit,passed:records.length-failed,failed,records,native_execution:0,historical_suites_rerun:0,P196:'UNDECIDED'};
}
