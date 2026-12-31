"use strict";
return function generate(source,parentFull,scannerText,parserText){
 const S=Function(scannerText)(),P=Function(parserText)();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const own=S.scan(source).filter(d=>!d.private);
 const moduleName="P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate";
 const opens=[...source.matchAll(/^open .+$/gm)].map(m=>m[0]).join("\n")+"\nopen "+own[0].namespace+"\n";
 const blocks=own.map(d=>{
  const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+clean(d.body)+")":clean(d.type);
  return "example "+d.binders+" :\n    "+type+" := by\n  "+(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "))+"\n\n#print axioms "+d.qualified+"\n";
 });
 const publicAudit="import "+moduleName+"\n\n"+opens+"\n"+blocks.join("\n");
 const appendix="\n/- Exact SAME growing A to R gate; inherited assertions remain literal. -/\n"+opens+"\n"+blocks.join("\n");
 return {public:publicAudit,full:"import "+moduleName+"\n"+parentFull+appendix};
};