"use strict";
function build(input) {
  if(input.schema!=="p196-centered-first-hit-same-rows-author-input-v1") throw Error("wrong input schema");
  const statements=input.endpoints.map(e=>e.header+e.proof);
  const prints=input.endpoints.map(e=>"#print axioms "+e.name).join("\n");
  const source=input.prelude+"\n"+statements.join("\n")+"\n"+prints+"\nend "+input.module+"\n";
  const auditPrelude="import "+input.module+"\nopen Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen Direct196Nongrowth\nopen Direct196Nongrowth.FullProfiledFrontier\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  const audit=auditPrelude+"\n"+input.endpoints.map(e=>{
    const args=e.name==="actual_center_cut_lower"?"t cut f hLate hf":e.name==="actual_seventh_iterate_matches"?"t cut L f s ht hf hs":"t cut L f d s ht hf hRun hWidth";
    return "#check @"+input.module+"."+e.name+"\n#print "+input.module+"."+e.name+"\n#print axioms "+input.module+"."+e.name+"\n\n"+e.header.replace("theorem "+e.name,"example")+" := by\n  exact "+input.module+"."+e.name+" "+args+"\n";
  }).join("\n");
  const endpoints=JSON.stringify({module:input.module,status:"SOURCE_ONLY_UNCOMPILED",endpoints:input.endpoints.map(e=>({name:input.module+"."+e.name,arguments:e.arity,complete_header:e.header,complete_statement_audit:true})),scope:input.fixed_context},null,2)+"\n";
  const design=JSON.stringify({schema:"p196-centered-first-hit-interface-design-v1",clock:input.fixed_context.clock,global_terminal_time:"t+6",selected_block_length:3,minimal_pending_leaf_input:{row:"columnSum f (2*cut+1)",admissibility:"NormalizationBridge.canonical_admissible from SAME hf",cut_lower:"actual_center_cut_lower gives14, hence13, from actual hLate",prefix:[18,16,13,5,"8 or17","6 or15"],interval:"forall6<=i<cut, F_i=9",center:"F_cut=16"},canonical_join:"actual_seventh_iterate_matches uses only finite columns, then carry_congr_upto",terminal_pullback:"actual_profiled_center_guard_pullback preserves SAME d/s run and actual next-row carry sum",unresolved:["Uniform centered leaf not yet imported or proved here.","Existing actual rich center frame is restricted to F5=6.","No global selector into this centered branch is asserted."],native_status:"SOURCE_ONLY_UNCOMPILED"},null,2)+"\n";
  return {source,audit,endpoints,design};
}
return build(input);
