return function normalizeLiteralBounds(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const records=[],ck=(name,passed,evidence=null)=>{records.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const[k,d]of Object.entries(I.dependencies)){const p=H.textPin(d.raw);ck("Whole dependency "+k,p.bytes===d.pin.bytes&&p.sha256===d.pin.sha256&&p.git_blob===d.pin.git_blob,p);}
 let source=I.dependencies.generic_source.raw;
 const edits=[];
 function replace(re,maker,kind){
   source=source.replace(re,(...args)=>{
     const old=args[0],n=maker(...args);
     edits.push({kind,before:old,after:n});
     return n;
   });
 }
 replace(/^([ \t]*)have (\w+) := low_bounds (\w+) ([89])$/gm,
   (old,ind,name,q,i)=>{
     const j=String(Number(i)+1);
     return ind+"have "+name+" : 10 * carry "+q+" "+j+" ≤ "+q+" "+i+" + carry "+q+" "+i+" ∧\n"+
       ind+"    "+q+" "+i+" + carry "+q+" "+i+" ≤ 10 * carry "+q+" "+j+" + 9 :=\n"+
       ind+"  low_bounds "+q+" "+i;
   },"literal_low_bounds");
 replace(/^([ \t]*)have (\w+) := back_bounds (\w+) (L|N|\(L\+1\)|\(L\+2\)) ([89]) (\w+) \(by omega\)$/gm,
   (old,ind,name,q,L,i,hq)=>{
     const j=String(Number(i)+1);
     return ind+"have "+name+" : 10 * backCarry "+q+" "+L+" "+i+" ≤ "+q+" "+i+" + backCarry "+q+" "+L+" "+j+" ∧\n"+
       ind+"    "+q+" "+i+" + backCarry "+q+" "+L+" "+j+" ≤ 10 * backCarry "+q+" "+L+" "+i+" + 9 :=\n"+
       ind+"  back_bounds "+q+" "+L+" "+i+" "+hq+" (by omega)";
   },"literal_back_bounds");
 replace(/^([ \t]*)have (\w+) := column_equation (\w+) ([89])$/gm,
   (old,ind,name,q,i)=>{
     const j=String(Number(i)+1);
     return ind+"have "+name+" : output "+q+" "+i+" + 10 * carry "+q+" "+j+" = "+q+" "+i+" + carry "+q+" "+i+" :=\n"+
       ind+"  column_equation "+q+" "+i;
   },"literal_column_equation");
 ck("Exactly22 explicit typed local results",edits.length===22,edits.map(e=>e.kind));
 let inverse=source;
 for(const e of edits.slice().reverse())inverse=U.one(inverse,e.after,e.before,e.kind+" inverse");
 ck("Exact whole source inverse",inverse===I.dependencies.generic_source.raw);
 const oldMeta=JSON.parse(I.dependencies.generic_metadata.raw);
 for(const endpoint of oldMeta.endpoints){
   const oldSig=U.signature(I.dependencies.generic_source.raw,endpoint.name);
   const newSig=U.signature(source,endpoint.name);
   ck("Complete public header unchanged "+endpoint.name,oldSig.header===newSig.header);
   ck("Complete public return unchanged "+endpoint.name,oldSig.returnType===newSig.returnType);
 }
 ck("All symbolic-index helper bodies unchanged",["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"].every(n=>U.decl(source,n)===U.decl(I.dependencies.generic_source.raw,n)));
 ck("No remaining implicit literal8/9 bounds",!/^([ \t]*)have \w+ := (?:low_bounds \w+ [89]|back_bounds \w+ (?:L|N|\(L\+1\)|\(L\+2\)) [89]|column_equation \w+ [89])/m.test(source));
 ck("No new proof command or assumption",edits.every(e=>e.after.includes(":=")&&e.after.trim().endsWith(e.before.split(":=")[1].trim())));
 ck("No audit mutation",H.textPin(I.dependencies.generic_audit.raw).git_blob===oldMeta.audit.git_blob);
 const metadata={...oldMeta,source:H.textPin(source)};
 const history={
   schema:"p196-cut-eight-ninth-literal-index-normalization-history-v1",
   reason:"Reviewer identified an unexecuted literal successor-index normalization risk. This preventive successor states22 existing helper results with their explicit numeral indices; no native failure is claimed.",
   original_packet:I.dependencies.original_packet.pin,
   original_source:I.dependencies.generic_source.pin,
   current_source:H.textPin(source),
   original_reproduction:I.original_reproduction,
   scope:"Only inferred local result types become explicit. All public callers, complete returns, proof tactics, helper declarations, literal audits and actual source are unchanged.",
   edits,
   native_failure:false,
   original_frozen:true
 };
 const findings=[
   "Nineteen low/back bounds now explicitly use8→9 or9→10.",
   "Three column equations now explicitly use the same numeral successor indices.",
   "All22 terms still invoke the exact original Foundation-derived helpers.",
   "Exact reverse edits restore the entire original source.",
   "Both generic public types and their full literal audit are unchanged.",
   "The actual seven-caller source, audit and metadata are unchanged.",
   "This is a preventive elaboration normalization, not an observed native defect.",
   "The substantive57178 mathematics remains for the ongoing independent source review.",
   "No old builder, proof suite, diagnostic solver, host or native execution is performed."
 ];
 const report={schema:"p196-cut-eight-ninth-normalization-author-v1",status:"PASS_DATA_ONLY_SOURCE_UNCOMPILED",
   checks:records.length,findings:findings.length,records,finding_records:findings,
   original:I.dependencies.generic_source.pin,current:H.textPin(source),
   actions:{native:false,host:false,old_builder:false,old_suite:false,ref:false}};
 return {generic_source:source,generic_audit:I.dependencies.generic_audit.raw,generic_metadata:metadata,
   actual_source:I.dependencies.actual_source.raw,actual_audit:I.dependencies.actual_audit.raw,
   actual_metadata:JSON.parse(I.dependencies.actual_metadata.raw),history,report};
};