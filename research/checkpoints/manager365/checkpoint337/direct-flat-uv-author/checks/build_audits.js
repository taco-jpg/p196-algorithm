function buildDirectFlatUVAudits(S,source,parentFull){
 const ns="Direct196Nongrowth.TwoEntryDirectFlatUVInverse";
 const mod="P196."+ns;
 const opens=["open DecimalDigits FoldedDecimal",
  "open Direct196Nongrowth.TwoEntryReversedHNineTransport",
  "open Direct196Nongrowth.TwoEntryReversedHFourTransport",
  "open "+ns].join("\n");
 const example=d=>{
  const result=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+")":d.type;
  const proof=d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ");
  return "example "+d.binders+" :\n    "+result+" := by\n  "+proof+"\n\n#print axioms "+d.qualified+"\n";
 };
 const own=S.scan(source).filter(d=>!d.private).map(example).join("\n");
 const publicBody="import "+mod+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+opens+"\n\n"+own;
 const prefix="import "+mod+"\n";
 const suffix="\n\n"+opens+"\n\n"+own;
 return {public:publicBody,full:prefix+parentFull+suffix,prefix,suffix};
}
