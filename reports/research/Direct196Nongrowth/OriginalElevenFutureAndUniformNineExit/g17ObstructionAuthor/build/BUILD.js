function build(I){
 const {H,U}=new Function(I.utilities+";return {H,U};")();
 for(const[k,v]of Object.entries(I.dependencies)){
  for(const field of ["git_blob","bytes","sha256"])if(H.textPin(v.raw)[field]!==v.pin[field])throw Error("Dependency identity "+k+" "+field);
 }
 const source=I.source_template,sig=U.signature(source,I.expected.endpoint);
 if(sig.names.length!==I.expected.public_arity)throw Error("Public arity");
 const audit="import "+I.expected.module+"\nopen DecimalDigits FoldedDecimal Direct196Nongrowth\nset_option autoImplicit false\nset_option Elab.async false\n\nexample "+sig.source_type+" :=\n  "+I.expected.module+"."+I.expected.endpoint+"\n    "+sig.names.join(" ")+"\n\n#print axioms "+I.expected.module+"."+I.expected.endpoint+"\n";
 for(const[k,v]of Object.entries({source,audit}))for(const field of ["git_blob","bytes","sha256"])if(H.textPin(v)[field]!==I.expected[k][field])throw Error("Output identity "+k+" "+field);
 return{source,audit};
}
