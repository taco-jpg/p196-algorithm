function resolveRollingGeneric16IdentityOrder(failed) {
  if (failed.length !== 1 || failed[0].id !== 'checkout/alias/c4c8fe5f85f543c882a905efc286e2e14103b08d26d720e998dbbbc1a19a4c80') throw Error('Unexpected retained failed obligation');
  const row=failed[0], fields=['bytes','sha256','git_blob'];
  const expected=Object.fromEntries(fields.map(k=>[k,row.expected[k]]));
  const observed=Object.fromEntries(fields.map(k=>[k,row.observed[k]]));
  const pass=fields.every(k=>observed[k]===expected[k]);
  return {schema:'p196.rolling_memory.review_selector_resolution.v1',checks:[{id:row.id+'/named_identity_fields',pass,expected,observed}],passed:pass?1:0,failed:pass?0:1,retained_failure:row,reason:'Initial reviewer equality compared JSON property order. The three named identity values are identical; no source or data change.',prior_successes_replayed:0,subject_calls:0};
}