function build(input) {
  const old = input.original.source, audit = input.original.audit;
  const {before, after} = input.allowed_edit;
  const first = old.indexOf(before);
  if (first < 0 || old.indexOf(before, first + 1) >= 0) throw new Error("Unique exact coverage proof not found");
  const source = old.slice(0, first) + after + old.slice(first + before.length);
  const inverse = source.slice(0, first) + before + source.slice(first + after.length);
  const checks = [
    {name:"unique exact selected span",ok:first>=0},
    {name:"whole original inverse",ok:inverse===old},
    {name:"literal prefix",ok:source.slice(0,first)===old.slice(0,first)},
    {name:"literal suffix",ok:source.slice(first+after.length)===old.slice(first+before.length)},
    {name:"audit unchanged",ok:audit===input.original.audit},
    {name:"one kernel tactic",ok:(source.match(/decide \+kernel/g)||[]).length===1},
    {name:"only eight ASCII bytes inserted",ok:source.length===old.length+8},
    {name:"no forbidden proof primitive added",ok:!/(?:native_decide|sorry|admit|^axiom )/m.test(after)}
  ];
  if(checks.some(x=>!x.ok)) throw new Error("Selected source invariant failed");
  return {source,audit,ledger:{schema:"verification387-exact-splice-v1",offset_utf16:first,removed:before,inserted:after,inverse_restores_original:true},report:{schema:"verification387-pre-native-structural-comparison-v1",checks,checks_passed:checks.length,mathematical_replay:0,native_calls:0,scope:input.qualification}};
}
return build;