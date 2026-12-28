function checkEarlierFiveWordsFocused(I){
  const s=I.pool[I.roles.source].body,a=I.pool[I.roles.audit].body;
  const name="global_not_nine_three_nongrowing_zero_ten_earlier_five_words";
  const ns="Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFiveWords";
  const pass=a.startsWith("import P196."+ns+"\n")&&a.includes("#print axioms "+ns+"."+name)&&s.includes("#print axioms "+name);
  return {status:pass?"PASS_SOURCE_ONLY_UNCOMPILED":"SOURCE_COMPARISON_FAILED",total:1,passed:pass?1:0,failed:pass?0:1,
    observations:[{name:"imported audit and public axiom queries",pass}],
    unchanged_other_observations:39,whole_checker_replayed:false,native:0};
}
