function buildWholeFuture(input) {
  if(input.module!=="P196.Direct196Nongrowth.DoubleGuardWholeFuture" ||
     input.endpoint!=="double_guard_whole_future_small") throw Error("literal module binding");
  return {
    schema:"p196-literal-source-build-output-v1",
    source:input.source_raw,
    audit:input.audit_raw,
    module:input.module,
    endpoint:input.endpoint,
    public_arity:11,
    conclusion_fields:6,
    dependencies:input.dependencies,
    caller_ledger:input.ledger,
    status:"SOURCE_ONLY_UNCOMPILED"
  };
}
return buildWholeFuture(input);
