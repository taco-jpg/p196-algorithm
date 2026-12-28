return function resolve(input,U) {
 const s=U.signature(input.bodies.foundation,"carry_bounded");
 const n=x=>x.replace(/\s+/g," ").trim();
 const checks=[
 {name:"three leading binders",pass:s.names.join(",")==="q,L,hq"},
 {name:"two dependent result binders",pass:n(s.returnType)==="∀ i, i ≤ L → carry q i ≤ 1"},
 {name:"source uses full five operands",pass:n(input.bodies.tenSource).includes("carry_bounded q L ha.2.2.1 i (by omega)")},
 {name:"other source/audit bytes unchanged",pass:input.pins.tenSource.git_blob==="86a4414b20e9388623357c43e16e7ce773bb1715"&&input.pins.globalSource.git_blob==="5bdcd2418159e8b85b44c38588d9c0e71b16ce2b"}
 ];
 return {status:checks.every(c=>c.pass)?"RESOLVED_REVIEWER_LEADING_ARITY":"UNRESOLVED",checks,providerType:s.source_type,explanation:"The provider has three leading parameters plus two dependent returned arguments. All source calls supplied five operands correctly. Only the reviewer leading-arity expectation was wrong.",sourceEdits:0,nativeInvocations:0,fullComparisonReplays:0};
};