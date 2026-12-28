function buildActualQ(inputText){
 const input=JSON.parse(inputText),{H,U}=new Function(input.utility.raw+";return {H,U};")();
 for(const name of ["donor","QCuts","QCutsAudit"]){const f=input[name],p=H.textPin(f.raw);if(p.git_blob!==f.pin.git_blob||p.bytes!==f.pin.bytes||p.sha256!==f.pin.sha256)throw Error("input pin mismatch "+name);}
 const start="  obtain ⟨e, N, he⟩",finish="  have hPair :=",old=input.donor.raw;
 const a=old.indexOf(start),b=old.indexOf(finish,a);
 if(a<0||b<=a)throw Error("canonical block anchors");
 const block=old.slice(a,b),bp=H.textPin(block);
 if(JSON.stringify(bp)!==JSON.stringify(input.canonical_block_pin))throw Error("canonical block changed");
 const {prefix,header,tail}=input.fragments;
 const source=prefix+header+" := by\n"+block+tail+"\n#print axioms "+input.endpoint+"\nend "+input.namespace+"\n";
 const audit="import "+input.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen SevenColumnProjection SevenColumn.Certificate\nopen Direct196Nongrowth.FirstJSixColumnImmediateQCuts\nset_option autoImplicit false\nset_option Elab.async false\n\n"+header.replace("theorem "+input.endpoint,"example")+" := by\n  exact "+input.namespace+"."+input.endpoint+" t ht d L hd hL hTarget\n\n#print axioms "+input.namespace+"."+input.endpoint+"\n";
 const sig=U.signature(source,input.endpoint);
 if(sig.names.join(" ")!=="t ht d L hd hL hTarget")throw Error("full7 construction");
 return {source,audit,metadata:{schema:"p196-agent387-actual-Q-first-construction-v1",module:input.module,endpoint:input.endpoint,source:H.textPin(source),audit:H.textPin(audit),input:H.textPin(inputText),canonical_block:bp,donor:input.donor.pin,QCuts:input.QCuts.pin,public_arity:7,audit_arguments:7,finite_table_rows:85,current_time_bound:54,predecessor_time_bound:53,current_width_bound:7,predecessor_width_bound:6,construction_count:1,author_comparisons:0,native_calls:0,inverse_calls:0,rank_propagations:0,source_only:true}};
}