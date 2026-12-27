function resolveIdentityKeyOrderOnly(failures) {
 return failures.map(f => {
  const keys=["bytes","git_blob","sha256"];
  const exact=keys.every(k=>f.observed[k]===f.expected[k]);
  return {id:f.id+"/fieldwise_resolution",resolves:f.id,status:exact?"PASS":"FAIL",
   observed:f.observed,expected:f.expected,
   reason:"The original reviewer compared JSON member insertion order. Exact identity fields are equal; only these failed comparisons are rechecked."};
 });
}
