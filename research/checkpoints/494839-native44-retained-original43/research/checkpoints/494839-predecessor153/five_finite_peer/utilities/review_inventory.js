function reviewNegativeSourceInventory(index,files,H,D) {
 const ck={},C=(k,v,d)=>{if(!v)throw Error(k+":"+JSON.stringify(d));ck[k]=(ck[k]||0)+1;};
 const byModule=new Map(files.map(f=>[f.module,f])),byName={},records=[];
 C("unique123_modules",files.length===123&&byModule.size===123);
 for(const f of files){
  const wanted=index.files.find(e=>e.module===f.module),p=H.pin(f.text);
  C("source_three_pins",wanted&&p.git_blob===wanted.git_blob&&p.bytes===wanted.bytes&&p.sha256===wanted.sha256,f.module);
  C("exact_namespace",f.text.includes("\nnamespace W20ScalarT240.Terminal22PersistentColumnFiveCut\n")&&f.text.endsWith("\nend W20ScalarT240.Terminal22PersistentColumnFiveCut\n"),f.module);
  C("exact_openings",f.text.includes("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeUnion\n"),f.module);
  C("exact_options",f.text.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n"),f.module);
  C("no_admission_terms",!/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|^\s*axiom\s/m.test(f.text),f.module);
  const ds=D(f.text),imports=f.text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),prints=f.text.match(/^#print axioms .+$/gm)||[];
  for(const d of ds){C("declaration_unique",!(d.name in byName),d.name);C("complete_declaration_identity",JSON.stringify(H.pin(d.full))===JSON.stringify(d.full_pin),d.name);byName[d.name]={...d,module:f.module,source:p};}
  records.push({module:f.module,path:f.path,kind:f.kind,pin:p,imports,prints,declarations:ds});
 }
 const allPrints=records.flatMap(f=>f.prints);
 C("exact1112_declarations",Object.keys(byName).length===1112);
 C("exact555_prints",allPrints.length===555);
 C("exact507_kernel_parts",Object.values(byName).filter(d=>/^part[0-9]+_[0-9]+$/.test(d.name)).length===507);
 const expectedPrints=new Set(Object.values(byName).filter(d=>d.kind==="theorem").map(d=>"#print axioms "+d.name));
 C("every_theorem_printed",allPrints.length===expectedPrints.size&&allPrints.every(x=>expectedPrints.has(x)));
 C("no_print_duplicates",new Set(allPrints).size===allPrints.length);
 return{schema:"P196.negative123.complete-source-inventory-review.v1",status:"PASS_SOURCE_IDENTITY",checks:ck,total_checks:Object.values(ck).reduce((a,b)=>a+b,0),counts:{sources:files.length,bytes:files.reduce((a,f)=>a+f.pin.bytes,0),declarations:Object.keys(byName).length,prints:allPrints.length},records,byName,subject_invocations:0};
}