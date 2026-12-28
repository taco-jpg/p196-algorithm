
function reviewThirdPreimageSource(S,inventoryRow,coreRows,acceptedInventory,lookup,H){
 const raw=S.raw,lines=raw.split('\n'),checks=[];
 const eq=(id,a,e)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(e),actual:a,expected:e});
 const has=(id,x)=>eq(id,raw.includes(x),true);
 eq('whole_source_transport_identity',S.exact,true);
 eq('source_bytes',S.pin.bytes,1442482);
 eq('source_sha256',S.pin.sha256,'10d02c55cc664886367affc3e63613b7a4f64ec5afacf53de15c1d3a0e26c1ad');
 eq('source_git_blob',S.pin.git_blob,'edd6e3e43bac08908ef336e34631fbac68074398');
 eq('exact_direct_import',lines.filter(x=>x.startsWith('import ')),['import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 has('namespace','namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001');
 for(const text of ['set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000','def originalStates : Nat := 7877','def quotientStates : Nat := 5817'])has('literal:'+text,text);
 const defs=lines.filter(x=>/^def /.test(x)).map(x=>x.match(/^def ([A-Za-z0-9_]+)/)[1]);
 eq('exact_fourteen_definitions',defs,['originalStates','quotientStates','originalTransitions','originalTerminalMasks','stateMap','quotientTransitions','quotientTerminalMasks','mapState','originalStep','quotientStep','originalOutput','quotientOutput','originalRun','quotientRun']);
 for(const name of ['originalTransitions','quotientTransitions'])has('opaque_array_decl:'+name,'def '+name+' : Array (Array Nat) := #[');
 for(const name of ['originalTerminalMasks','stateMap','quotientTerminalMasks'])has('opaque_array_decl:'+name,'def '+name+' : Array Nat := #[');
 eq('public_theorems',lines.filter(x=>/^theorem /.test(x)).map(x=>x.match(/^theorem ([A-Za-z0-9_]+)/)[1]),['transition_mask_certificate','quotient_language_eq']);
 eq('private_theorem',lines.filter(x=>/^private theorem /.test(x)).map(x=>x.match(/^private theorem ([A-Za-z0-9_]+)/)[1]),['run_equivalence']);
 eq('ordered_prints',lines.filter(x=>x.startsWith('#print axioms ')),['#print axioms transition_mask_certificate','#print axioms quotient_language_eq']);
 const certificate='theorem transition_mask_certificate :\n    ∀ s : Fin originalStates,\n      mapState s.val < quotientStates ∧\n      originalOutput s.val = quotientOutput (mapState s.val) ∧\n      ∀ a : Fin 19,\n        originalStep s.val a < originalStates ∧\n        mapState (originalStep s.val a) = quotientStep (mapState s.val) a := by\n  decide +kernel';
 has('exact_finite_certificate_source',certificate);
 const induction='private theorem run_equivalence (s : Nat) (hs : s < originalStates)\n    (xs : List (Fin 19)) :\n    originalRun s xs < originalStates ∧\n    mapState (originalRun s xs) = quotientRun (mapState s) xs := by\n  induction xs generalizing s with\n  | nil => exact ⟨hs, rfl⟩\n  | cons a xs ih =>\n      have ht := (transition_mask_certificate ⟨s, hs⟩).2.2 a\n      have hr := ih (s := originalStep s a) ht.1\n      refine ⟨hr.1, ?_⟩\n      change mapState (originalRun (originalStep s a) xs) =\n        quotientRun (quotientStep (mapState s) a) xs\n      rw [hr.2, ht.2]';
 has('exact_arbitrary_start_induction_source',induction);
 const language='theorem quotient_language_eq (xs : List (Fin 19)) :\n    originalOutput (originalRun 0 xs) =\n      quotientOutput (quotientRun (mapState 0) xs) := by\n  have hr := run_equivalence 0 (by decide) xs\n  have hm := (transition_mask_certificate ⟨originalRun 0 xs, hr.1⟩).2.1\n  simpa only [hr.2] using hm';
 has('exact_final_output_statement_and_proof',language);
 for(const text of [
 'def mapState (s : Nat) : Nat := stateMap.getD s 0',
 '(originalTransitions.getD s #[]).getD a.val 0',
 '(quotientTransitions.getD s #[]).getD a.val 0',
 'def originalOutput (s : Nat) : Nat := originalTerminalMasks.getD s 0',
 'def quotientOutput (s : Nat) : Nat := quotientTerminalMasks.getD s 0',
 '| s, a :: rest => originalRun (originalStep s a) rest',
 '| s, a :: rest => quotientRun (quotientStep s a) rest'
 ])has('definition:'+text,text);
 eq('single_large_finite_certificate_site',(raw.match(/decide \+kernel/g)||[]).length,1);
 eq('no_admission_or_new_axiom',/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(raw),false);
 eq('no_eval_reduce_commands',/^#(?:eval|reduce)\b/m.test(raw),false);
 eq('inventory_source_API_absent',inventoryRow.source_API,null);
 eq('inventory_object_absent',inventoryRow.object,null);
 eq('inventory_direct_imports',inventoryRow.direct_imports,['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 eq('inventory_ordered_endpoints',inventoryRow.ordered_printed_endpoints,[
 'Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.transition_mask_certificate',
 'Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.quotient_language_eq']);
 eq('accepted_Core_inventory_transport',acceptedInventory.exact,true);
 eq('thirteen_accepted_Core_rows',coreRows.length,13);
 eq('accepted_Core_inventory_count',acceptedInventory.data.modules.length,13);
 const acceptedByModule=new Map(acceptedInventory.data.modules.map(x=>[x.module,x]));
 for(const row of coreRows){
  const a=acceptedByModule.get(row.module);
  eq('current_import_supplier:'+row.module,!!a,true);
  if(!a)continue;
  eq('current_import_status:'+row.module,row.status,'FULL_ADOPTED_ACCEPTED_CORE_CLOSURE');
  eq('current_source_pin:'+row.module,{bytes:row.source.bytes,sha256:row.source.sha256,git_blob:row.source.git_blob},{bytes:a.source_bytes,sha256:a.source_sha256,git_blob:a.source_git_blob});
  eq('current_object_pin:'+row.module,{bytes:row.object.bytes,sha256:row.object.sha256},{bytes:a.object_bytes,sha256:a.object_sha256});
  eq('current_import_edges:'+row.module,row.direct_imports,a.direct_p196_imports);
 }
 eq('cached_later_API_lookup',lookup.peer_cached_locator_found,false);
 const failed=checks.filter(x=>!x.pass);
 return{schema:'p196.third_preimage_minimization.source_API_metadata_comparisons.v1',
 status:failed.length?'FAIL':'PASS',comparison_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,
 scope:'Opaque source identities, exact public API and local proof text, and current Core13 readiness only.',
 source_programs_executed:0,finite_certificate_evaluations:0,table_or_transition_evaluations:0,old_validators_replayed:0,
 captured_api:{certificate,private_induction:induction,language_theorem:language},
 declaration_names:defs};
}
