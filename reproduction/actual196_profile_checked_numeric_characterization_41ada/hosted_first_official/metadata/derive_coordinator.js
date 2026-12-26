function deriveCoordinator(parent, config, derive, H) {
  let text = parent;
  const edits = [];
  function put(from, to, count) {
    const found = text.split(from).length - 1;
    if (found !== count) throw new Error('Exact coordinator literal: ' + from + ': ' + found + '/' + count);
    edits.push({from, to, count}); text = text.split(from).join(to);
  }
  function all(from,to) { const count=text.split(from).length-1; if (!count) throw new Error('Missing coordinator literal: '+from); put(from,to,count); }
  all('profile_compact_native_witness/compile_repair_0001', config.d);
  all('compact-native-witness','checked-numeric-characterization');
  all('ProfileCompactNativeWitness',config.group);
  all('COMPACT_NATIVE_WITNESS','CHECKED_NUMERIC_CHARACTERIZATION');
  all('CompactNativeWitness','CheckedNumericCharacterization');
  put("PLAN_SHA = '1a09a123d846d5b1836573f4947f436ba6b8ecbfee93f310fd5c23fdaccbb0d3'","PLAN_SHA = '__HOSTED_PLAN_SHA__'",1);
  put("['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',\n           'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator']",
      "['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactCertificateCompleteness']",1);
  all('== 2849','== 2760'); all('Original 2849 entries','Original 2760 entries'); all('All original2849 protected bytes','All original2760 protected bytes');
  put("'original_protected_paths': 2849","'original_protected_paths': 2760",1);
  all('== 2850','== 2761'); put("'original_compile_protection_entries': 2850","'original_compile_protection_entries': 2761",1);
  put("plan['official_plan_files'] > 2850","plan['official_plan_files'] > 2761",1);
  all('== 90','== 87'); put("'accepted_dependencies': 90, 'target_closure': 91","'accepted_dependencies': 87, 'target_closure': 88",1);
  put('Actual 90-import inventory','Actual 87-import inventory',1); all('== 91','== 88');
  all('== 3633','== __RESTORATION_COUNT__'); all('EXACT_3633_SOURCE_BOUND_INPUTS_RESTORED','EXACT___RESTORATION_COUNT___SOURCE_BOUND_INPUTS_RESTORED');
  all('All3633 restored paths','All__RESTORATION_COUNT__ restored paths');
  put("len(parent_inventory['files']) == 395","len(parent_inventory['files']) == 1704",1); put('Original 395 prepared source files','Original 1704 prepared source files',1);
  put("plan['official_plan_files'] + 180","plan['official_plan_files'] + 174",1);
  all("'061897abb010a9d730623d1cf4f1883c5aa8791a092dcf602702dfdcc830f0e4', 4063","'"+config.ready_sha256+"', 4103");
  put("for key in ('official_plan_sha256', 'wrapper_sha256', 'freezer_source_review_sha256')","for key in ('official_plan_sha256', 'wrapper_sha256')",1);
  put("    checked(package / 'independent_freezer_source_review.json', plan['freezer_source_review_sha256'])\n","",1);
  put("'Actual expected plan, wrapper and independent freezer review are required'","'Actual expected plan and wrapper are required; the final source review includes the metadata freezer'",1);
  put("review['old_import_compiles'] == review['old_proof_replays'] == 0,\n         'Independent hosted operations scope'",
      "review['old_import_compiles'] == review['old_proof_replays'] == 0 and\n          review['metadata_freezer_source_reviewed'] is True and\n          review['actual_compiled_inputs_reviewed'] is True,\n          'Independent hosted operations, metadata freezer and actual original compiled evidence scope'",1);
  all('EXACT_ORIGINAL_NATIVE_WITNESS_REPAIR1_STDOUT_ROOT_AND_PEER_ACCEPTED_OFFICIAL_PENDING',
      'EXACT_ORIGINAL_STAGE1_STDOUT_SOURCE_REVIEWED_SAME_OBJECT_OFFICIAL_PENDING');
  const result=derive(parent,edits,H);
  if(result.source!==text)throw new Error('Source forward match');
  return result;
}
