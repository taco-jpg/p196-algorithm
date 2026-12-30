function buildSevenThreeForward(input){
 const {H,U}=new Function(input.engine+input.parser+"return{H,U};")();
 const module="P196.Direct196Nongrowth.SevenThreeForwardObstruction";
 let source=input.prefix+input.helpers+"\n"+input.scalars+"\n";
 for(const p of input.publics)source+=p.header+p.body+"\n";
 for(const p of input.publics)source+="#print axioms "+p.name+"\n";
 source+="end "+module+"\n";
 let audit="import "+module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const signatures=input.publics.map(p=>{const s=U.signature(source,p.name);if(s.names.length!==p.arity)throw Error(p.name+" arity");audit+=s.header.replace("theorem "+p.name,"example")+" := by\n  exact "+module+"."+p.name+" "+s.names.join(" ")+"\n\n";return{name:p.name,arity:p.arity,header:s.header,names:s.names};});
 for(const p of input.publics)audit+="#print axioms "+module+"."+p.name+"\n";
 return{source,audit,metadata:{schema:"p196-seven-three-forward-author-metadata-v1",module,source:H.textPin(source),audit:H.textPin(audit),publics:signatures,scalarNames:input.scalarNames,status:"SOURCE_ONLY_UNCOMPILED",native_calls:0,global_claim:false,source_corrections:0,audit_corrections:1}};
}
