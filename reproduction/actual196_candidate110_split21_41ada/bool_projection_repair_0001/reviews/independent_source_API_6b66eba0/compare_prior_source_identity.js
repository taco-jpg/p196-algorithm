return function comparePriorSourceIdentity(prior, expected) {
  const keys=["bytes","sha256","git_blob"];
  const observed=keys.map(key=>prior.source[key]);
  const wanted=keys.map(key=>expected[key]);
  return {id:"source.old_API_pin.fieldwise",pass:JSON.stringify(observed)===JSON.stringify(wanted),observed,wanted};
};