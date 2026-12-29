function checkEvenMiddleTransportHistoryFocused433(input) {
  const condition=input.history.preparation.every(x=>(Object.prototype.hasOwnProperty.call(x,"comparison_invocations")?x.comparison_invocations:Object.prototype.hasOwnProperty.call(x,"comparisons")?x.comparisons:undefined)===0);
  return {schema:"p196-even-middle-transport-focused-history-v1",status:condition?"PASS_SOURCE_HISTORY":"FAIL_SOURCE_HISTORY",focused_invocations:1,observations:[{name:"Only the corrected explicit-zero preparation history predicate",status:condition?"PASS":"FAIL"}],passed:condition?1:0,failed:condition?[]:["preparation history"],completed_groups_replayed:0,extra_controls:0,native:0};
}
