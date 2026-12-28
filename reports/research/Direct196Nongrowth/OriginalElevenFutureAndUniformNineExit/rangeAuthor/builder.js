function build(input,U) {
  const source = input.prelude + "\nnamespace " + input.namespace + "\n\n" +
    input.helpers.map(x=>x.raw.trimEnd()+"\n").join("\n") + "\n" +
    input.scalar_source.trimEnd()+"\n\n"+input.public_source.trimEnd()+"\n\n"+
    (input.source_query ? "#print axioms "+input.endpoint+"\n" : "")+
    "end "+input.namespace+"\n";
  const signature=U.signature(source,input.endpoint);
  if(signature.names.length!==input.intended_args)throw Error("Public arity mismatch");
  const audit="import "+input.module+"\n\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n\n"+
    "example\n    "+signature.source_type+" := by\n"+
    "  exact "+input.namespace+"."+input.endpoint+" "+signature.names.join(" ")+"\n\n"+
    (input.audit_query ? "#print axioms "+input.namespace+"."+input.endpoint+"\n" : "");
  return {source,audit,signature};
}
