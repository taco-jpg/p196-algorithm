function reviewEscapeTraceSource(a,d,t,c,s,cl,sourceRaw,driverRaw,providers,pins,H,pending){
 const checks=[],findings=[];
 const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push({check:name});};
 const eq=(name,x,y)=>check(name,H.equal(x,y));
 const norm=x=>x.replace(/\s+/g," ").trim();
 const imports=x=>[...x.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 eq("whole source pin",H.textPin(sourceRaw),a.subject.source);
 eq("whole driver pin",H.textPin(driverRaw),a.subject.driver);
 eq("API whole source",a.subject.full_source_utf8,sourceRaw);
 eq("API whole driver",a.complete_public_type_driver.full_source_utf8,driverRaw);
 eq("type packet full driver",t.whole_driver_utf8,driverRaw);
 eq("declaration document",a.complete_declarations.document,pins.declarations);
 eq("type document",a.full_type_packet.document,pins.types);
 eq("contract document",a.used_defining_contracts.document,pins.contracts);
 eq("SDK document",a.standard_library_contracts.document,pins.sdk);
 eq("closure document",a.dependency_closure.document,pins.closure);
 eq("current providers",a.current_authority.providers,pins.providers);
 eq("13 declarations",d.declarations.length,13);
 eq("two complete public types",t.types.length,2);
 eq("public declarations exactly enumerated",d.declarations.filter(x=>!x.private).map(x=>x.qualified_name),t.types.map(x=>x.qualified_name));
 eq("source declaration order",[...sourceRaw.matchAll(/^(?:private )?(?:theorem|def|structure|inductive) ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),d.declarations.map(x=>x.name));
 for(const x of d.declarations){
  const n=x.qualified_name;
  eq("source declaration range "+n,sourceRaw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);
  check("full header prefix "+n,x.full_declaration.startsWith(x.full_header));
  eq("header pin "+n,H.textPin(x.full_header),x.header_identity);
  eq("declaration pin "+n,H.textPin(x.full_declaration),x.declaration_identity);
  eq("declaration source "+n,x.source,a.subject.source);
 }
 for(const x of t.types){
  const n=x.qualified_name,z=d.declarations.find(y=>y.qualified_name===n);
  eq("complete source type "+n,x.complete_source_type,z.full_header);
  check("complete imported example "+n,driverRaw.includes(x.complete_imported_example));
  eq("example pin "+n,H.textPin(x.complete_imported_example),x.example_identity);
  eq("imported type pin "+n,H.textPin(x.complete_imported_type),x.type_identity);
  let header=z.full_header.slice((z.kind+" "+z.name+" ").length),depth=0,at=-1;
  for(let i=0;i<header.length;i++){const ch=header[i];if("({[".includes(ch))depth++;else if(")}]".includes(ch))depth--;else if(ch===":"&&depth===0){at=i;break;}}
  check("public type top-level separator "+n,at>=0);
  eq("all explicit original binders and conclusion "+n,norm(x.complete_imported_type),norm("∀ "+header.slice(0,at).trimEnd()+","+header.slice(at+1)));
 }
 const audits=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("source ordered audits",audits(sourceRaw),a.ordered_axiom_audits);
 eq("driver ordered audits",audits(driverRaw),a.ordered_axiom_audits);
 eq("type packet ordered audits",t.ordered_axiom_audits,a.ordered_axiom_audits);
 check("no proof placeholders or alternate execution",!/(?:^|\s)(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\b|^\s*#(?:eval|reduce)\b/m.test(sourceRaw+"\n"+driverRaw));
 const supplier=new Map();
 for(const x of c.whole_sources){eq("whole defining supplier "+x.module,H.textPin(x.full_source_utf8),x.source);supplier.set(x.source.git_blob,x.full_source_utf8);const r=providers.providers.find(y=>y.module===x.module),p=pending[x.module];check("supplier is qualified or exact selected parent "+x.module,!!r||!!p);if(r)eq("qualified supplier source "+x.module,r.source,x.source);else if(p)eq("selected parent supplier source "+x.module,p.source,x.source);}
 for(const x of c.contracts){const raw=supplier.get(x.source.git_blob),n=x.qualified_name;check("contract whole owner "+n,typeof raw==="string");if(typeof raw==="string"){eq("contract exact range "+n,raw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);eq("contract UTF8 start "+n,H.utf8(raw.slice(0,x.source_start_utf16)).length,x.source_start_byte);eq("contract UTF8 end "+n,H.utf8(raw.slice(0,x.source_end_utf16)).length,x.source_end_byte);}eq("contract header identity "+n,H.textPin(x.full_header),x.header_identity);eq("contract declaration identity "+n,H.textPin(x.full_declaration),x.declaration_identity);check("contract complete header "+n,x.full_declaration.startsWith(x.full_header));}
 const sdk=new Map();
 for(const x of s.whole_sources){eq("whole official SDK "+x.module,H.textPin(x.full_source_utf8),x.source);check("official pinned release "+x.module,/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(x.official_url));sdk.set(x.source.git_blob,x.full_source_utf8);}
 for(const x of s.contracts){const raw=sdk.get(x.source.git_blob),n=x.qualified_name;check("SDK whole owner "+n,typeof raw==="string");if(typeof raw==="string"){eq("SDK exact range "+n,raw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);if(x.source_start_byte!==undefined)eq("SDK byte start "+n,H.utf8(raw.slice(0,x.source_start_utf16)).length,x.source_start_byte);if(x.source_end_byte!==undefined)eq("SDK byte end "+n,H.utf8(raw.slice(0,x.source_end_utf16)).length,x.source_end_byte);}eq("SDK header pin "+n,H.textPin(x.full_header),x.header_identity);eq("SDK declaration pin "+n,H.textPin(x.full_declaration),x.declaration_identity);check("SDK literal header "+n,x.full_declaration.startsWith(x.full_header));}
 for(const x of (s.generated_bindings||[])){const raw=sdk.get(x.source.git_blob);check("generated binding whole SDK "+x.qualified_name,typeof raw==="string");if(typeof raw==="string")eq("generated binding command "+x.qualified_name,raw.slice(x.source_start_utf16,x.source_end_utf16),x.complete_generation_command);eq("generated command pin "+x.qualified_name,H.textPin(x.complete_generation_command),x.generation_identity);let ref=s;for(const k of x.structure.contract_path)ref=ref[k];eq("generated structure source "+x.qualified_name,ref.source,x.structure.source);eq("generated structure module "+x.qualified_name,ref.module,x.structure.module);}

 const nodes=new Map(cl.nodes.map(x=>[x.module,x])),byModule=new Map(providers.providers.map(x=>[x.module,x]));
 eq("14 retained qualified parents",cl.nodes.filter(x=>x.status==="EXACT_ADOPTED155_PROVIDER").length,14);
 for(const x of cl.nodes){
  eq("whole closure source "+x.module,H.textPin(x.full_source_utf8),x.source);
  eq("literal closure imports "+x.module,imports(x.full_source_utf8),x.imports);
  for(const im of x.imports||[])check("project import closure "+x.module+" -> "+im,!im.startsWith("P196.")||nodes.has(im));
  if(x.module===a.subject.module){eq("own source closure",x.source,a.subject.source);eq("own import list",x.imports,imports(sourceRaw));eq("own uncompiled",x.status,"SOURCE_ONLY_UNCOMPILED");continue;}
  const actual=byModule.get(x.module);check("current qualified module "+x.module,!!actual);
  eq("retained exact authority "+x.module,x.qualification.authority,pins.providers);
  let row=providers;for(const k of x.qualification.path||[])row=row?.[k];
  eq("exact qualified row locator "+x.module,row,actual);
  eq("entire preserved original scope "+x.module,x.qualification.complete_original_scope,actual);
  eq("qualified source "+x.module,x.source,actual?.source);eq("qualified object "+x.module,x.object,actual?.object);eq("qualified imports "+x.module,x.imports,actual?.imports);
 }
 eq("public API type table",a.public_types,t.types);
 eq("public API declaration table",a.own_declarations,d.declarations);
 return{checks,findings,comparisons:checks.length};
}
function reviewEscapeTraceRoot(A,D,T,C,S,L,providers,pins,H,R,I,Add,current){
 const projection={...A,full_type_packet:{document:A.full_type_packet},complete_public_type_driver:{full_source_utf8:A.complete_public_type_driver}};
 const r=reviewEscapeTraceSource(projection,D,T,C,S,L,A.subject.full_source_utf8,A.subject.full_driver_utf8,providers,pins,H,{});
 const ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 const source=A.subject.full_source_utf8,driver=A.subject.full_driver_utf8,full=n=>D.declarations.find(x=>x.name===n).full_declaration;
 eq("exact public endpoints",A.ordered_axiom_audits,["P196.OriginalMotifEscapeTrace.escape_edge_loop_data","P196.OriginalMotifEscapeTrace.escape_edge_target_motif_zero"]);
 ck("11 private declarations",D.declarations.filter(x=>x.private).length===11);
 ck("zero pending imports",A.counts.pending_parents===0&&A.counts.qualified_parents===14);
 eq("current source absent from consumed set",current.excluded_source_ids.includes(A.subject.source.git_blob),false);
 for(const t of T.types){
  ck("nonempty explicit "+t.name,t.complete_imported_type.includes("(hNonempty : a.motif ≠ [])"));
  ck("exact literal Word explicit "+t.name,t.complete_imported_type.includes("(hWord : a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word))"));
  ck("complete original edge explicit "+t.name,t.complete_imported_type.includes("(e : MotifEdge a b)"));
  ck("no defect or return premise "+t.name,!/centralDefect|hreturn|BaseSafe|MotifDynamics/.test(t.complete_imported_type));
 }
 for(const term of ["r 0 = s","∀ j, r (xs.length + j) = p j","Transition (r i)","induction hp with"])
  ck("full trace prefix extension "+term,full("path_prepend_trace").includes(term));
 eq("literal original input",full("escapePairs").includes("[17,9,9,10,9,8]"),true);
 for(const port of ["⟨1,0,1,1,false⟩","⟨1,1,1,8,true⟩","⟨1,1,1,0,true⟩","⟨1,1,0,0,true⟩","⟨1,1,0,9,true⟩","⟨1,0,0,8,true⟩"])ck("complete trace port "+port,full("escapeTrace").includes(port));
 ck("full ordinary acceptance",full("escape_trace_accepts").includes("Accepts (width escapeWord) (columns escapeWord) escapeTrace")&&full("escape_trace_accepts").includes("∀ i : Fin 6"));
 ck("strict full-port collision exactly two three",full("escape_trace_collision").includes("∀ l r : Fin 7")&&full("escape_trace_collision").includes("escapeTrace l.val = escapeTrace r.val")&&full("escape_trace_collision").includes("l.val = 2 ∧ r.val = 3"));
 const b=full("escape_edge_loop_data");
 for(const term of ["congrArg Word.pairs hWord","congrArg Word.center hWord","e.prefixPath","e.loop","e.suffix","e.terminal","hPortLeft","hPortRight","accepting_state_eq_actual","escape_trace_accepts","List.take_left","List.drop_left","have hemit : emit (⟨1,1,1,0,true⟩ : State) 9 1 = 0 := by decide","rw [hemit] at hout"])ck("original proof interface "+term,b.includes(term));
 for(const term of ["congrArg List.sum e.bridge_layout","nat_sum_append, nat_sum_append, hout","omega"])ck("exact target mass cancellation "+term,full("escape_edge_target_motif_zero").includes(term));
 eq("empty added source",Add.full_source_before_utf8,"");eq("empty added driver",Add.full_driver_before_utf8,"");
 eq("whole added source",Add.full_source_after_utf8,source);eq("whole added driver",Add.full_driver_after_utf8,driver);
 eq("inverse before whole pin",H.textPin(I.full_before_utf8),I.before);eq("inverse after whole pin",H.textPin(I.full_after_utf8),I.after);
 eq("inverse current source",I.after,A.subject.source);eq("inverse literal driver",I.driver_unchanged,A.subject.driver);
 let forward=I.full_before_utf8,backward=I.full_after_utf8;
 for(const region of I.regions){ck("inverse unique before",forward.split(region.before).length===2);forward=forward.replace(region.before,region.after);ck("inverse unique after",backward.split(region.after).length===2);backward=backward.replace(region.after,region.before);}
 eq("whole forward source inverse",forward,source);eq("whole backward source inverse",backward,I.full_before_utf8);
 for(const t of T.types)ck("public header unchanged",I.full_before_utf8.includes(t.complete_source_type));
 const donors=new Map(R.whole_donors.map(x=>[x.source.git_blob,x]));
 for(const donor of donors.values()){eq("whole donor "+donor.module,H.textPin(donor.full_source_utf8),donor.source);eq("qualified donor "+donor.module,providers.providers.find(x=>x.module===donor.module).source,donor.source);}
 for(const x of R.copies){
  const d=donors.get(x.donor.source.git_blob),n=x.donor.name;
  eq("literal own reuse "+n,source.slice(x.local.source_start_utf16,x.local.source_end_utf16),x.local.complete_declaration);
  eq("literal donor reuse "+n,d.full_source_utf8.slice(x.donor.source_start_utf16,x.donor.source_end_utf16),x.donor.complete_declaration);
  eq("literal same proof "+n,x.local.complete_declaration,x.donor.complete_declaration);
  eq("reuse full source index "+n,D.declarations[x.local.declaration_index].full_declaration,x.local.complete_declaration);
 }
 r.schema="P196_ESCAPE_TRACE_ROOT_COMPLETE_PEER_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);return r;
}
