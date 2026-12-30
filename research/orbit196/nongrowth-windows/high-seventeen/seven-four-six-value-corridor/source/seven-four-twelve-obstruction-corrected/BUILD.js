function build(I){
  const {U,H}=new Function(I.support_code+"return {U,H};")();
  for(const f of[I.root36,I.guard])if(JSON.stringify(U.pin(f.raw))!==JSON.stringify(f.pin))throw Error("Input pin");
  const copied=I.copy_names.map(n=>H.block(I.root36.raw,n));
  const source=I.parts.preamble+"\n"+copied.join("\n\n")+"\n\n"+
    I.parts.scalars+"\n"+I.parts.small+"\n"+I.parts.guard+"\n"+I.parts.ports+"\n"+I.parts.main+"\n"+
    I.public_names.map(n=>"#print axioms "+n).join("\n")+"\nend "+I.module+"\n";
  const endpoints=I.public_names.map((n,i)=>{
    const d=H.signature(source,n),args=H.binders(d.header,n);
    if(args.length!==I.claimed_arities[i])throw Error("Public arity "+n+" "+args.length);
    return{name:n,qualified_name:I.module+"."+n,arity:args.length,arguments:args,header:d.header,result:d.result,full_type:"∀ "+d.binders.trim()+", "+d.result};
  });
  const audit="import "+I.module+"\n\nset_option autoImplicit false\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
    endpoints.map(e=>"example"+e.header.slice(("theorem "+e.name).length)+":= by\n  exact "+
      e.qualified_name+" "+e.arguments.map(a=>a.name).join(" ")+"\n").join("\n")+"\n"+endpoints.map(e=>"#print axioms "+e.qualified_name).join("\n")+"\n";
  const metadata=JSON.stringify({schema:"p196-seven-four-twelve-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",
    module:I.module,source:U.pin(source),audit:U.pin(audit),public_count:endpoints.length,
    explicit_arguments:endpoints.reduce((a,e)=>a+e.arity,0),endpoints,
    direct_imports:[{module:"P196.Direct196Nongrowth.SevenFourFollowingCorridor",source:I.root36.pin,status:"SOURCE_ONLY_UNCOMPILED_PEER_PENDING"},
      {module:"P196.Direct196Nongrowth.Double",source:I.guard.pin}],
    copied_private_declarations:I.copy_names.map((n,j)=>({name:n,source:I.root36.pin.git_blob,literal:copied[j]})),
    guard_semantics:"The current S lower inlet plus its next reflected inlet; the second inlet z is unrestricted.",
    room_semantics:"Current i<N on F derives strict i+1<N+2 on E and i+1<N+3 on D/U/R.",
    free_bits:"No reflected-after Q or S assignment; no M phase occurs in the caller domain.",
    parent_suite_replay:false,native_calls:0,actual24_edits:0},null,2)+"\n";
  return{source,audit,metadata};
}
