function verifyOriginalUniformNineBranchesPacket(F,H){
 const rows=[];const ck=(name,pass,detail=null)=>rows.push({name,pass:!!pass,detail});const J=p=>JSON.parse(F[p]);const eq=(a,b)=>H.canon(a)===H.canon(b);const norm=s=>s.replace(/\s+/g,' ').trim();const pin=p=>H.fingerprint(F[p]);
 const T=J('PUBLIC_TYPES.json'),C=J('PUBLIC_COMPOSITION.json'),A=J('ACTUAL51_APPLICATIONS.json'),auth=J('SOURCE_AUTHORITY.json'),scope=J('SOURCE_SCOPE.json'),copies=J('EXACT_COPIES.json'),recipe=J('AUTHOR_DATA_INPUT_RECIPE.json');
 for(const x of recipe.inputs)ck('complete-input:'+x.path,typeof F[x.path]==='string'&&eq(pin(x.path),x.pin));
 const s=F[T.source.file],audit=F[T.audit.file],PT=J('reference/ParentPublicTypes.json'),PC=J('reference/ParentPublicComposition.json'),PA=J('reference/ParentActual49Application.json'),PR=J('reference/ParentIndependentSourceReview.json');
 const sp=o=>({bytes:o.bytes,sha256:o.sha256,git_blob_sha1:o.git_blob_sha1,mode:o.mode});
 ck('current-source-pin',eq(pin(T.source.file),sp(T.source)));ck('current-audit-pin',eq(pin(T.audit.file),sp(T.audit)));
 ck('standard-type-fields',T.complete_source_type===T.full_type&&T.complete_literal_audit_type===T.full_literal_type);
 ck('expanded-parent-literal-not-source-alias-copy',T.full_literal_type!==T.full_type&&C.parent_literal_goal!==C.parent_source_goal);
 ck('original17-telescope-identical',T.public_telescope===PT.public_telescope&&T.public_telescope===PR.public_telescope);
 let groups=[],start=0,d=0;for(let i=0;i<T.public_telescope.length;i++){if(T.public_telescope[i]==='('){if(!d)start=i;d++;}if(T.public_telescope[i]===')'){d--;if(!d)groups.push(T.public_telescope.slice(start,i+1));}}
 ck('original17-groups',groups.length===17&&d===0);ck('original14-proposition-groups',groups.filter(x=>!/^\((t|d|L)\s*:/.test(x)).length===14);
 ck('original17-14-five-counts',eq([T.original_binders,T.original_premises,T.conclusion_implications],[17,14,5]));
 ck('exact-outer-five-implications',C.original_prefix.slice(T.public_telescope.length).split('→').length-1===5);
 ck('original-prefix-matches-parent',PT.full_type.startsWith(C.original_prefix)&&PT.full_literal_type.startsWith(C.original_prefix)&&T.full_type.startsWith(C.original_prefix)&&T.full_literal_type.startsWith(C.original_prefix));
 ck('whole-parent-source-conclusion-preserved',PT.full_type.slice(C.original_prefix.length)===C.parent_source_goal&&T.full_type.includes(C.parent_source_goal));
 ck('whole-parent-expanded-literal-preserved',PT.full_literal_type.slice(C.original_prefix.length)===C.parent_literal_goal&&T.full_literal_type.includes(C.parent_literal_goal));
 ck('current-exact-public-source-type',s.includes('theorem '+T.endpoint.split('.').at(-1)+T.full_type+C.proof));
 ck('current-exact-literal-audit-type',audit.includes('example'+T.full_literal_type+' :=\n'));
 ck('parent-review-candidate',PR.candidate.commit==='bc523b5e1b1e94dfd410777db299b6dd8febb8da'&&PR.candidate.commit===auth.parent.commit);
 ck('parent-review-source-type',PR.complete_source_type===PT.full_type);ck('parent-review-expanded-literal',PR.complete_literal_audit_type===PT.full_literal_type);
 ck('parent-review-genuine-source-only',PR.status==='PASS_UNCOMPILED'&&PR.compiled===false&&PR.native_acceptance===false&&PR.candidate_corrections_requested===0);
 ck('parent-review-complete-pin',eq(pin(auth.parent.review_copy),auth.parent.review_pin));
 ck('source-three-exact-imports',eq(s.split('\n').filter(x=>x.startsWith('import ')),['import '+PT.module,'import NormalSixteenExit','import NormalOneFourteenCompletePorts']));
 ck('literal-one-import',eq(audit.split('\n').filter(x=>x.startsWith('import ')),['import '+T.module]));
 ck('one-public-three-private-declarations',s.split('\n').filter(x=>x.startsWith('theorem ')).length===1&&s.split('\n').filter(x=>x.startsWith('private theorem ')).length===3);
 ck('zero-new-caller-premises',T.new_public_premises===0&&A.caller_premise_delta===0&&scope.additional_public_premises===0);
 for(const r of copies.private_rows)ck('private-exact-copy:'+r.name,s.includes(r.span)&&F[r.provider].includes(r.span)&&eq(H.fingerprint(r.span),r.pin));
 ck('three-exact-private-copies',copies.private_count===3&&copies.private_rows.length===3&&scope.new_private_proofs===0);
 ck('exact-complete49-derivation-span',PC.public_proof.includes(C.exact_49_derivation_span)&&C.proof.includes(C.exact_49_derivation_span)&&eq(H.fingerprint(C.exact_49_derivation_span),copies.public_derivation.pin));
 ck('whole-parent-direct-first-conjunct',C.proof.includes('refine ⟨hPrevious, ?_⟩'));
 ck('all-original-parent-arguments',C.proof.includes(C.parent_endpoint+'\n      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine'));
 ck('same-witnesses-chosen-once',C.proof.includes('obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hEntryBody⟩ := hExisting'));
 ck('whole-parent-witness-body-retained',C.proof.includes('refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hEntryBody, ?_⟩')&&C.new_guarded_appendix.includes(C.old_same_witness_body));
 ck('same-forward-body-projection',C.proof.includes('have hBody := hEntryBody.1\n'+C.exact_49_derivation_span));
 ck('new-guards-are-conclusions',C.proof.indexOf('intro hQ23one hQ24nine hQ25nine hU26nine hU28one')>C.proof.indexOf('hEntryBody, ?_')&&!C.original_prefix.includes('hU28'));
 ck('two-separate-conditional-branches',C.proof.includes('  constructor\n  · intro hU29nine')&&C.proof.includes('\n  · intro hU29fourteen'));
 ck('guarded-appendix-identical-source-and-literal',T.full_type.includes(C.new_guarded_appendix)&&T.full_literal_type.includes(C.new_guarded_appendix));
 ck('common49-binding-reused',eq(A.complete_common49,PA.rows)&&eq(C.supplier_argument_prefix,PA.rows.map(x=>x.actual)));
 function terms(t){let out=[],s='',depth=0;for(const c of t.trim()){if(c==='(')depth++;if(c===')')depth--;if(/\s/.test(c)&&!depth){if(s){out.push(s);s='';}}else s+=c;}if(s)out.push(s);return out;}
 for(let i=0;i<A.suppliers.length;i++){
  const q=A.suppliers[i],v=J(q.receipt),api=J(q.interfaces)[q.short_endpoint],prefix=q.key+'_';
  ck(prefix+'exact-source-header',norm(F[q.source]).includes(norm(api.header+' := by')));
  ck(prefix+'literal-audit-header',norm(F[q.audit]).includes(norm(api.literal_audit_header.replace('theorem '+q.short_endpoint,'theorem literal_'+q.short_endpoint))));
  ck(prefix+'interface-copy-exact',api.header===q.header&&api.literal_audit_header===q.literal_header&&eq(api.argument_names,q.formals));
  ck(prefix+'all51-formals',q.formals.length===51&&eq(q.formals.slice(0,49),PA.rows.map(x=>x.formal))&&q.formals[49]==='hOne'&&q.formals[50]===(q.key==='nine'?'hNine':'hFourteen'));
  const start=C.proof.indexOf(q.endpoint)+q.endpoint.length,end=i===0?C.proof.indexOf('\n  · intro hU29fourteen',start):C.proof.length;
  const call=terms(C.proof.slice(start,end)),want=PA.rows.map(x=>x.actual).concat(['hU28one',q.key==='nine'?'hU29nine':'hU29fourteen']);
  ck(prefix+'51-application-count',call.length===51);
  for(let n=0;n<51;n++)ck(prefix+'argument'+String(n+1).padStart(2,'0')+':'+q.formals[n],call[n]===want[n]);
  const literalResult=q.literal_header.split(' :\n')[1].trim();
  const expanded=literalResult.replace(/\b(A|P|U)\b/g,m=>({A:'(columnSum a V)',P:'(columnSum p W)',U:'(columnSum d L)'}[m]));
  ck(prefix+'exact-expanded-result-substitution',literalResult===q.literal_result&&expanded===q.expanded_result&&T.full_type.includes(expanded)&&T.full_literal_type.includes(expanded));
  ck(prefix+'no-opaque-new-conclusion-alias',!/(Matched|SixteenExitRows|FourteenNextValues|FourteenAncestorRows)/.test(q.expanded_result));
  ck(prefix+'saved-three-stage-success',v.status==='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'&&v.stages.length===3);
  ck(prefix+'saved-source-pin',eq(pin(q.source),v.source));ck(prefix+'saved-audit-pin',eq(pin(q.audit),v.audit));
  for(const st of v.stages){ck(prefix+'stage:'+st.stage,st.returncode===0&&!st.timed_out&&st.seconds>0&&st.seconds<60&&eq(st.object,v.object)&&st.dependency_objects_unchanged===true&&st.foundation_unchanged===true&&st.runtime_unchanged===true);ck(prefix+'log:'+st.stage,eq(pin('reference/'+q.key+'_'+st.log),st.log_binding));}
  ck(prefix+'standard-axioms',eq(v.axioms.slice().sort(),['Classical.choice','Quot.sound','propext']));
  const bound=auth.suppliers.find(x=>x.key===q.key);ck(prefix+'exact-checked-object-authority',eq(bound.object,v.object)&&bound.native_reruns===0);
 }
 const actual=J('SUPPLIER_SOURCE_READBACK.json');ck('four-current-supplier-whole-bodies',actual.rows.length===4);
 for(const r of actual.rows)ck('supplier-remote-body:'+r.local_copy,r.whole_body_match===true&&eq(pin(r.local_copy),sp(r)));
 const closure=J('EXACT_SOURCE_CLOSURE.json');ck('three-imports-qualified-closure',closure.direct_imports.length===3&&closure.current_full_original_native_manifest===null&&closure.standalone_checked_object_union.count===closure.standalone_checked_object_union.rows.length);
 const bymod=new Map();for(const r of closure.standalone_checked_object_union.rows){ck('unique-saved-module:'+r.module,!bymod.has(r.module)&&/^[a-f0-9]{64}$/.test(r.sha256));bymod.set(r.module,r.sha256);}
 ck('Root468-source-claim-handoff',scope.owner==='Root468'&&scope.fence===1&&scope.scope_event===13326&&scope.task==='p196-f86-original17-uniform-nine-two-actual51-exits');
 ck('source-only-not-native-approval',scope.status==='SOURCE_ONLY_UNCOMPILED'&&T.source_only_uncompiled===true&&auth.full_source_compiled===false&&auth.native_acceptance===false&&auth.new_object===null&&auth.control_approval===false);
 for(const[k,v]of Object.entries(scope.execution))ck('current-zero-execution:'+k,v===0);
 ck('no-new-forbidden-proof-term',!/(^|\W)(sorry|admit|sorryAx|native_decide|axiom)(\W|$)/m.test(s.replace(/\/\*[\s\S]*?\*\//g,'')));
 ck('no-unsafe-or-opaque-source',!/^\s*(unsafe|opaque|partial)\s/m.test(s));
 ck('no-new-enumeration-or-generic-proof',A.new_enumeration===false&&A.generic_proof_rerun===false);
 ck('one-print-in-source-and-audit',s.split('\n').filter(x=>x.startsWith('#print axioms ')).length===1&&audit.split('\n').filter(x=>x.startsWith('#print axioms ')).length===1);
 ck('P196-undecided',scope.P196==='UNDECIDED'&&auth.P196==='UNDECIDED');
 const failed=rows.filter(x=>!x.pass).length;return {schema:1,status:failed?'FAIL_CURRENT_SOURCE_DATA':'PASS_CURRENT_SOURCE_DATA_UNCOMPILED',checks:rows.length,passed:rows.length-failed,failed,source:sp(T.source),audit:sp(T.audit),records:rows,qualifications:scope.qualifications,execution:scope.execution};
}
