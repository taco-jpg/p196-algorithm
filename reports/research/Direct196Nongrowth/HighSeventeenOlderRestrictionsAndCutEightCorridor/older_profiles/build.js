function build(input, hash) {
  const P=new Function(input.parser+";return {decl};")();
  function block(s,m) {
    const p=s.indexOf(m);if(p<0)throw Error("missing block "+m);
    const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);
    return (e<0?s.slice(p):s.slice(p,p+1+e)).trim();
  }
  const old=P.decl(input.donor.raw,"theorem residual_third_column_seven");
  const stop=old.body.indexOf("  have hv7 : carry v 7 = 0 := by omega");
  if(stop<0)throw Error("missing exact donor setup boundary");
  if(!old.body.startsWith("by\n"))throw Error("donor tactic boundary");
  const setup=old.body.slice(3,stop);
  const helpers=input.helpers.map(n=>block(input.donor.raw,"private theorem "+n)).join("\n\n");
  const prelude="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.OlderHighAdjacentBounds\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Exact actual-carry seventh profiles after SAME X growth and three nongrowing edges. The corrected X bases are 2,3,3,4. Old DATA counts are not used. The high K-back port excludes M6=12; the retained M6=3/M7=3/M8=9 arm bounds M9. No actual196 occurrence or unqualified global exclusion is asserted.\n-/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+input.module+"\n\n";
  const bodies=input.endpoints.map((e,i)=>"theorem "+e.name+"\n    "+e.domain+" :\n    "+e.result+" := by\n"+(i===0?setup+e.proof_tail:e.proof));
  const source=prelude+helpers+"\n\n"+bodies.join("\n")+"\n"+input.endpoints.map(e=>"#print axioms "+e.name).join("\n")+"\nend "+input.module+"\n";
  const parsed=input.endpoints.map(e=>P.decl(source,"theorem "+e.name));
  const audit="import "+input.module+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+parsed.map(d=>"example "+d.domain+" :\n    "+d.result+" := by\n  exact "+input.module+"."+d.marker.replace("theorem ","")+" "+d.names.join(" ")+"\n").join("\n")+"\n"+input.endpoints.map(e=>"#print axioms "+input.module+"."+e.name).join("\n")+"\n";
  const endpoints={schema:"p196-complete-literal-endpoints-v1",status:input.status,module:input.module,source_pin:hash(source),audit_pin:hash(audit),endpoints:parsed.map(d=>({name:d.marker.replace("theorem ",""),arity:d.names.length,args:d.names,domain:d.domain,result:d.result,header:d.header})),helpers:input.helpers,dependencies:[{module:"P196.Foundations.LychrelDigitSums",status:"ACCEPTED_BASE",git_blob:input.foundation.pin.git_blob},{module:"P196.Direct196Nongrowth.OlderHighAdjacentBounds",status:"SOURCE_ONLY_UNCOMPILED",source_git_blob:hash(input.root_bounds.source).git_blob}],native_stages:0};
  const ledger={schema:"p196-older-seventh-proof-provenance-v1",donor_pin:hash(input.donor.raw),whole_literal_helper_names:input.helpers,setup_pin:hash(setup),corrected_four_profiles:input.corrected_four_profiles,root_bound_calls:[["growing_matched_next_of_previous_and_output",15,4],["growing_next_bound_of_matched_previous",10,1],["three_nongrowing_outputs_from_small_high_pair",21,1],["growing_matched_next_lower_of_next_back",11,1],["nongrowing_nine_then_next_lt_eighteen",12,1]],history:input.history,no_new_actual_premise:true,actual_attachment:"pending SAME-witness extraction"};
  const note=input.note+"\n\nThe standalone first endpoint takes the full original26 physical context plus a conclusion-compatible M7 in {3,12}; its M6=3/12 alternatives are conditional. The second derives this M7 split from the actual matched carry and applies the Root inequalities. The first endpoint preserves both corrected X bases in each M6 branch. No old producer or corrected join has been run.\n";
  const raws={source,audit,endpoints:JSON.stringify(endpoints,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",note};
  return Object.fromEntries(Object.entries(raws).map(([k,raw])=>[k,{raw,pin:hash(raw)}]));
}
