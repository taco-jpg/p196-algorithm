function buildDelayedAudit(input){
 const R=new Function(input.reader.text+";return makeTypeReader();")(),defs=JSON.parse(JSON.stringify(input.parent_definitions));
 for(const name of [...input.source.matchAll(/^def (\w+)/gm)].map(x=>x[1]))defs[name]=R.defFrom(input.source,name);
 const N=R.normalizer(defs),name="same_selected_five_four_nine_delayed_start",d=R.declaration(input.source,name),old=R.declaration(input.parent_audit,"same_selected_five_four_nine_immediate_endpoint_literal");
 const rendered=new Function("ast","counter",input.renderer.text+";return render(ast);")(N(d.resultAst[3]),{next:0});
 const ns="P196.Research.OneEightLow111LowerEightDelayedStart";
 return `import OneEightLow111LowerEightDelayedStartCore\n\nnamespace ${ns}\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- Complete original22 literal interface. The entire parent immediate-endpoint\n   literal result is retained byte-for-byte as the left conjunct. Every new\n   delayed-return predicate is expanded with lexical alpha-safe substitution.\n   SAME return interval and caller guards are preserved; no native admission\n   is asserted by this audit. -/\n\ntheorem ${name}_literal\n${old.groups.map(g=>`    (${g.name} : ${g.type})`).join("\n")}\n :\n    (${old.result}) ∧\n    (${rendered}) := by\n  exact ${name}\n    ${d.groups.map(g=>g.name).join(" ")}\n\n#check ${name}_literal\n#print axioms ${name}_literal\nend ${ns}\n`;
}
