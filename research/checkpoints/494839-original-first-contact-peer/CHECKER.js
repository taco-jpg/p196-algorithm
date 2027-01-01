function checkFirstContactPacket(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const A=JSON.parse(I.api.raw),PA=JSON.parse(I.parentAPI.raw),V=JSON.parse(I.inverse.raw),src=I.source.raw,drv=I.driver.raw,C=A.complete_source_closure,PC=PA.complete_source_closure;
 for(const [k,v]of Object.entries(I))if(v&&typeof v.raw==="string"&&v.pin)eq("Whole input "+k,H.textPin(v.raw),pin(v.pin));
 eq("API complete source text",A.whole_source_utf8,src);
 eq("API subject source",A.subject.source,pin(I.source.pin));eq("API subject driver",A.subject.driver,pin(I.driver.pin));
 eq("Full imported driver text",A.complete_public_type_driver.full_text,drv);
 eq("Driver pin",A.complete_public_type_driver.source,pin(I.driver.pin));
 eq("Ten declarations",A.own_declarations.length,10);
 eq("Seven private declarations",A.own_declarations.filter(d=>d.visibility==="private").length,7);
 eq("Three public declarations",A.own_declarations.filter(d=>d.visibility==="public").length,3);
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const clean=strip(src),names=[...clean.matchAll(/^(?:private\s+)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive)\s+(\S+)/gm)].map(m=>m[1]);
 eq("Exact declaration inventory",names,A.own_declarations.map(d=>d.name));
 ok("No unsupported proof entry or axiom shortcut",!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\b|#eval|#reduce|run_tac|trustLevel/m.test(clean));
 eq("Only new source import",clean.split("\n").filter(l=>l.startsWith("import ")),["import P196.CarrySwitchOriginalFirstReserveLoss"]);
 eq("Only imported driver import",drv.split("\n").filter(l=>l.startsWith("import ")),["import P196.CarrySwitchOriginalFirstContact"]);
 for(const l of src.split("\n").filter(l=>l.startsWith("open ")))ok("Driver retains lexical opening "+l,drv.split("\n").includes(l));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false"])ok("Source and driver option "+opt,src.includes(opt)&&drv.includes(opt));
 ok("Driver noncomputable section",drv.includes("\nnoncomputable section\n"));
 for(const d of A.own_declarations){
  eq("Declaration source "+d.name,pin(d.source),pin(I.source.pin));
  eq("Full declaration slice "+d.name,src.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  ok("Full header prefixes declaration "+d.name,d.full_declaration.startsWith(d.full_header+" :="));
  eq("Header identity "+d.name,H.textPin(d.full_header),pin(d.header_identity));
  eq("Declaration identity "+d.name,H.textPin(d.full_declaration),pin(d.declaration_identity));
  eq("Qualified declaration "+d.name,d.qualified_name,A.subject.namespace+"."+d.name);
  eq("Private/public prefix "+d.name,d.full_header.startsWith("private "),d.visibility==="private");
  eq("Complete stated type "+d.name,d.full_type,"∀ "+d.binders+",\n  "+d.return_type);
 }
 eq("Three public type rows",A.public_types.length,3);
 eq("Public declaration order",A.public_type_order,A.own_declarations.filter(d=>d.visibility==="public").map(d=>d.qualified_name));
 eq("Public type order exact",A.public_types.map(p=>p.name),A.public_type_order);
 eq("Driver public-type summary count",A.complete_public_type_driver.public_types,A.public_types.length);
 for(const p of A.public_types){
  const d=p.source_declaration_path.reduce((x,k)=>x[k],A);
  eq("Type source "+p.index,pin(p.source),pin(I.source.pin));eq("Type driver "+p.index,pin(p.driver),pin(I.driver.pin));
  eq("Type exact own header "+p.index,p.full_header,d.full_header);eq("Type exact own full type "+p.index,p.full_type,d.full_type);
  eq("Type own header slice "+p.index,src.slice(p.source_header_start_utf16,p.source_header_end_utf16),p.full_header);
  eq("Imported example full slice "+p.index,drv.slice(p.driver_start_utf16,p.driver_end_utf16),p.full_imported_example);
  eq("Imported example identity "+p.index,H.textPin(p.full_imported_example),pin(p.example_identity));
  const header=d.full_header.replace(new RegExp("^theorem\\s+"+d.name+"\\b"),"example");
  eq("Exact imported header and all explicit arguments "+p.index,p.full_imported_example,header+" :=\n  @"+d.qualified_name+" "+d.explicit_arguments.join(" "));
 }
 const sourceAudits=[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),driverAudits=[...drv.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("Three exact source audit names",sourceAudits,A.ordered_audits.map(x=>x.slice(A.subject.namespace.length+1)));
 eq("Three full driver audit names",driverAudits,A.ordered_audits);
 eq("API driver audit summary count",A.complete_public_type_driver.ordered_audits,A.ordered_audits.length);
 eq("Two whole file additions",V.files.length,2);
 for(const f of V.files){const r=f.logical_module===A.subject.module?I.source:I.driver;eq("Addition empty predecessor "+f.logical_module,f.before,null);eq("Addition exact current pin "+f.logical_module,pin(f.after),pin(r.pin));eq("Addition full current text "+f.logical_module,f.after_text,r.raw);}
 eq("Addition never executed",V.executed,false);
 eq("Seven exact copied private adapters",A.literal_private_adapter_copies.length,7);
 for(const c of A.literal_private_adapter_copies){
  const own=A.own_declarations.find(x=>x.name===c.name),owner=I.owners[c.source.git_blob];
  eq("Adapter physical owner "+c.name,pin(owner.pin),pin(c.source));
  eq("Adapter exact local body "+c.name,c.text,own.full_declaration);
  eq("Adapter credited literal identity "+c.name,H.textPin(c.text),pin(c.text_identity));
  ok("Adapter exact original whole body "+c.name,owner.raw.includes(c.text));
  eq("Adapter original visibility "+c.name,c.visibility,"private");
  ok("Adapter remains local private "+c.name,own.full_header.startsWith("private theorem "));
 }
 eq("42 defining contracts",A.direct_defining_contracts.contracts.length,42);
 for(const c of A.direct_defining_contracts.contracts){
  const owner=I.owners[c.source.git_blob],tag=c.qualified_name;
  eq("Contract exact owner identity "+tag,pin(owner.pin),pin(c.source));
  eq("Contract complete source extent "+tag,owner.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  ok("Contract header prefix "+tag,c.full_declaration.startsWith(c.full_header));
  eq("Contract header hash "+tag,H.textPin(c.full_header),pin(c.header_identity));
  eq("Contract full declaration hash "+tag,H.textPin(c.full_declaration),pin(c.declaration_identity));
  const m=C.modules.find(m=>m.module===c.module);eq("Contract current closure source "+tag,m&&pin(m.source),pin(c.source));
 }
 const st=A.standard_arithmetic_contract,so=I.owners[st.source.git_blob];
 eq("Exact standard arithmetic source",pin(so.pin),pin(st.source));
 eq("Exact bundled Int multiplication lemma",so.raw.slice(st.source_start_utf16,st.source_end_utf16),st.full_declaration);
 ok("Standard nonnegative left factor",st.full_declaration.includes("(h₁ : a ≤ b) (h₂ : 0 ≤ c) : c * a ≤ c * b"));
 eq("Corrected FirstReserveLoss API exact",A.current_authority.first_API,pin(I.parentAPI.pin));
 eq("Exact closed FirstReserveLoss peer",A.current_authority.first_peer,pin(I.parentPeer.pin));
 eq("54 source cone rows",C.modules.length,54);
 eq("53 inherited authority rows literal",C.modules.slice(0,-1),PC.modules);
 eq("Exact one new own row",C.modules.at(-1),{module:A.subject.module,source:pin(I.source.pin),imports:["P196.CarrySwitchOriginalFirstReserveLoss"],status:"SOURCE_ONLY_UNCOMPILED",object:null,new_native_or_full_type_credit:0});
 eq("Exact prior39 qualified count",C.counts.current_original_qualified,PC.counts.current_original_qualified);
 eq("Exact five unresolved affine carriers",C.counts.affine_carriers_pending,PC.counts.affine_carriers_pending);
 eq("One added uncompiled source",C.counts.uncompiled_sources,PC.counts.uncompiled_sources+1);
 const mod=new Set(C.modules.map(m=>m.module)),derived=[];
 eq("Unique complete module names",mod.size,C.modules.length);
 for(const m of C.modules){for(const imp of m.imports||[]){ok("No missing project import "+m.module+" -> "+imp,!imp.startsWith("P196.")||mod.has(imp));if(mod.has(imp))derived.push({from:m.module,to:imp});}}
 const norm=xs=>xs.map(e=>e.from+" -> "+e.to).sort();
 eq("Every exact project edge",norm(C.project_edges),norm(derived));
 eq("71 complete project edges",C.project_edges.length,71);
 eq("Parent graph plus one own import",norm(C.project_edges),norm([...PC.project_edges,{from:A.subject.module,to:"P196.CarrySwitchOriginalFirstReserveLoss"}]));
 eq("Complete topological module set",[...C.topological_order].sort(),[...mod].sort());
 const positions=new Map(C.topological_order.map((m,i)=>[m,i]));
 for(const e of C.project_edges)ok("Dependency topological order "+e.from+" -> "+e.to,positions.get(e.to)<positions.get(e.from));
 const defs=A.own_declarations.filter(d=>d.visibility==="public");
 for(const d of defs){ok("Retains admissibility "+d.name,d.binders.includes("(ha : FoldedDecimal.Admissible L q)"));ok("Retains actual low support "+d.name,d.binders.includes("(hLow :"));ok("Retains GreatestActual "+d.name,d.binders.includes("(hc : GreatestActual q L threshold c)"));ok("Same supplied starting n "+d.name,d.full_type.includes("actualStock q L c n "));}
 ok("Strict-prefix endpoint inequality retained",defs[0].full_header.includes("j<t")&&defs[0].full_header.includes("s+p*k≤t"));
 ok("First contact explicitly after full period",defs[1].return_type.startsWith("p<t ∧"));
 ok("Full Candidate return remains a premise",defs[1].binders.includes("(hReturn : iterate profileSuccessor p c=c)"));
 ok("Contact index explicitly in actual stock range",defs[1].return_type.includes("i<(stockLengths")&&defs[1].return_type.includes("(actualRuns q L (n+t))).length"));
 ok("Contact stock bounds and negative cycle retained",defs[1].return_type.includes("1≤actualStock q L c n t i")&&defs[1].return_type.includes("actualStock q L c n t i≤2")&&defs[1].return_type.includes("cycleStockShift c p i<0"));
 ok("Exact residue and quotient equation",defs[1].return_type.includes("actualStock q L c n (t%p) i+")&&defs[1].return_type.includes("((t/p : Nat) : Int)*cycleStockShift c p i"));
 ok("Horizon witness remains separate",defs[2].binders.includes("(n i0 : Nat)")&&defs[2].return_type.includes("∃ i : Nat")&&!defs[2].return_type.includes("i=i0"));
 ok("Inclusive first failed time bound",defs[2].return_type.includes("p<t ∧ t≤reserveLossHorizon"));
 return {schema:"P196_ORIGINAL_FIRST_CONTACT_DISTINCT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),execution:{source:0,driver:0,provider:0,native:0,endpoint:0,ref:0}};
}