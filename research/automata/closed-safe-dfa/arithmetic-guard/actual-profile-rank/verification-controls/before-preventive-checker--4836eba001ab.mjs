/* Pure text and metadata checker. No proof, compiler, network, process, or native execution. */
export function checkPositiveRank(I,H){
 const checks=[],add=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>H.canonical(a)===H.canonical(b),pin=(s,p)=>eq(H.textPin(s),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const S=I.source.raw,D=I.driver.raw,M="P196.CarrySwitchOriginalActualProfilePositiveRank",N="N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank";
 add("source complete identity",pin(S,I.source.pin));add("driver complete identity",pin(D,I.driver.pin));
 add("source import",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.CarrySwitchOriginalStockMass"]));
 add("driver import",eq([...D.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[M]));
 add("exact namespace",S.includes("namespace "+N+"\n")&&S.includes("end "+N+"\n"));
 add("actualRuns exact lexical owner",S.includes("open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns)\n")&&!S.includes("CarrySwitchOriginalRuns (actualRuns)"));
 add("two declarations",I.declarations.length===2);
 for(const d of I.declarations){
 add(d.name+" complete span",S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 add(d.name+" complete header",S.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
 add(d.name+" header identity",pin(d.full_header,d.header_identity));add(d.name+" full identity",pin(d.full_declaration,d.declaration_identity));add(d.name+" owner",eq(d.source,I.source.pin));
 }
 const T=I.types,t=T.public_types[0],d=I.declarations[1];
 add("one public type",T.public_types.length===1);add("one private helper",I.declarations[0].visibility==="private"&&d.visibility==="public");
 add("exact declaration locator",eq(t.api_declaration_locator,["own_declarations",1]));add("full expected type",t.full_type===d.full_type);
 add("exact required statement",t.full_type==="(q : Nat → Nat) → (L threshold : Nat) →\n    (ha : FoldedDecimal.Admissible L q) → (c : Candidate) →\n    (hc : ActualProfile q L threshold c) →\n    0 < N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c");
 add("six arguments",eq(t.explicit_arguments,["q","L","threshold","ha","c","hc"]));add("type source",eq(t.source,I.source.pin));add("type driver",eq(t.driver,I.driver.pin));
 add("complete example",D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
 add("exact example type and application",t.full_imported_example==="example :\n  ("+t.full_type+") :=\n  @"+t.qualified_name);add("example identity",pin(t.full_imported_example,t.example_identity));
 add("source audit order",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),T.literal_ordered_audits));
 add("driver audit order",eq([...D.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),T.ordered_audits));
 for(const x of ["DecimalWidthGrowth.width_lower_bound q L n ha","hc (8*finiteTotal+9)","have hHalf : fullWidth q L n / 2 = finiteTotal := hMass.symm","change n+4*L ≤ 4*fullWidth q L n+4 at hWidth","actual_stock_length_decomposition\n      q L threshold c (8*finiteTotal+9) n hReal","⟨hControl,hCoordinates⟩","N152CarrySeparation.CarrySwitchProfileFragments.rank_ofFn"])add("proof attachment "+x,S.includes(x));
 add("no duplicated realizes_fits",!S.includes("realizes_fits"));
 const c=I.correction,e=c.edits[0];add("one lexical edit",c.edits.length===1);
 add("forward lexical edit",c.source_before_utf8.slice(0,e.start_utf16)+e.after+c.source_before_utf8.slice(e.start_utf16+e.before.length)===S);
 add("inverse lexical edit",S.slice(0,e.start_utf16)+e.before+S.slice(e.start_utf16+e.after.length)===c.source_before_utf8);
 add("old source identity",pin(c.source_before_utf8,c.old_source));
 for(const d of I.declarations)add(d.name+" exact preserved declaration",c.source_before_utf8.includes(d.full_declaration));
 add("whole source addition",I.inverse.files[0].before_utf8===""&&I.inverse.files[0].after_utf8===S);
 add("whole driver addition",I.inverse.files[1].before_utf8===""&&I.inverse.files[1].after_utf8===D);
 add("no original definitions changed",I.inverse.original_definitions_changed===false);
 const rows=I.closure.modules,by=new Map(rows.map(r=>[r.module,r])),owners=new Map(I.owner.current_owners.map(r=>[r.module,r])),order=new Map(I.closure.topological_order.map((m,i)=>[m,i]));
 add("48 modules",rows.length===48&&by.size===48);add("44 qualified objects",rows.filter(r=>r.object).length===44);add("4 rows without object",rows.filter(r=>!r.object).length===4);
 for(const [i,r] of rows.entries()){
 add(r.module+" order",order.get(r.module)===i);
 for(const m of r.imports)add(r.module+" import "+m,m==="Std"||(by.has(m)&&order.get(m)<i));
 if(r.module===M){add("own current source",eq(r.source,I.source.pin)&&r.object===null);continue;}
 const o=owners.get(r.module);
 for(const k of ["source","imports","object","qualification","status"])add(r.module+" preserved "+k,!!o&&eq(r[k]??null,o[k]??null));
 if(r.latest_owner_report)add(r.module+" no invented adoption",r.latest_owner_report.formal_adoption===null&&r.latest_owner_report.new_object_credit===0);
 }
 add("complete edges",eq(I.closure.edges,rows.flatMap(r=>r.imports.map(to=>({from:r.module,to})))));
 add("26 defining contracts",I.contracts.contracts.length===26);
 for(const c of I.contracts.contracts){
 const w=I.owner_sources[c.source.git_blob],r=by.get(c.module);
 add(c.qualified_name+" owner identity",!!w&&pin(w.raw,c.source));add(c.qualified_name+" current source",!!r&&eq(r.source,c.source));
 add(c.qualified_name+" complete span",!!w&&w.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 add(c.qualified_name+" header span",!!w&&w.raw.slice(c.source_header_start_utf16,c.source_header_end_utf16)===c.full_header);
 add(c.qualified_name+" declaration hash",pin(c.full_declaration,c.declaration_identity));add(c.qualified_name+" header hash",pin(c.full_header,c.header_identity));add(c.qualified_name+" public owner",c.visibility==="public");
 }
 add("no source provider type or native invocation",I.inverse.source_provider_type_or_native_invocations===0);
 return{schema:"P196_ACTUAL_PROFILE_POSITIVE_RANK_STATIC_CHECKS_V1",comparison_count:checks.length,findings:checks.filter(c=>!c.pass),checks,source_or_driver_elaboration:false};
}
