function checkHighWindow(I,H,T){
 const R=[],C=(name,ok)=>R.push({name,ok:!!ok}),E=H.equal;
 C("source pin",E(H.textPin(I.source),I.source_pin)); C("driver pin",E(H.textPin(I.driver),I.driver_pin));
 C("entry token gate",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source+I.driver));
 const ds=I.declarations.declarations,ts=I.types.types;
 C("three own/two public declarations",ds.length===3&&ds.filter(d=>!d.private).length===2);
 for(const d of ds){C(d.name+" extent",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);C(d.name+" source",E(d.source,I.source_pin));C(d.name+" header identity",E(H.textPin(d.full_header),d.header_identity));C(d.name+" body identity",E(H.textPin(d.full_declaration),d.declaration_identity));C(d.name+" start byte",H.textPin(I.source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);C(d.name+" end byte",H.textPin(I.source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);}
 const publicNames=ds.filter(d=>!d.private).map(d=>d.qualified_name);
 C("two complete types/two audits",ts.length===2&&I.types.ordered_qualified_audits.length===2);
 C("public order",E(publicNames,ts.map(t=>t.qualified_name))); C("ordered audits",E(publicNames,I.types.ordered_qualified_audits));
 const audits=s=>(s.match(/^#print axioms .+$/gm)||[]).map(s=>s.slice(14));
 C("source audit names",E(audits(I.source),publicNames));C("driver audit names",E(audits(I.driver),publicNames));
 for(const t of ts){const d=ds.find(d=>d.qualified_name===t.qualified_name);C(t.name+" complete imported type",!!d&&T.typeFromHeader(d.full_header)===t.complete_imported_type&&t.complete_source_type===t.complete_imported_type);C(t.name+" exact example",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.driver_example);C(t.name+" quantified RHS",t.driver_example.endsWith("@"+t.qualified_name));C(t.name+" body and header",d.full_declaration===t.full_declaration&&d.full_header===t.source_header);C(t.name+" type identity",E(H.textPin(t.complete_imported_type),t.type_identity));C(t.name+" source and driver",E(t.source,I.source_pin)&&E(t.driver,I.driver_pin));}
 C("exact positive mass premise",ds[1].full_header.includes("(hpos : 0 < (C.frame i).motif.sum)"));
 C("exact original numeric entry",ds[2].full_header.includes("(hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)"));
 C("bounded state window",ts.every(t=>t.source_header.includes("d < p")));
 C("threshold exactly nine",ts.every(t=>t.source_header.endsWith("9 ≤ q")&&!t.source_header.includes("10 ≤")));
 C("same original a+d state",ds[2].full_header.includes("certificateState C i k (a + d)"));
 C("no hidden return or actuality premise",ts.every(t=>!/(?:hReturn|hphase|ActualProfile|hLow)/.test(t.source_header)));
 C("public finite injection reused",I.source.includes("fin_injective_le (p + 1) p f hinj"));
 C("positive mass supplier used",I.source.includes("actual196_attached_motif_mass_pos C s.1 s.2 (n + a) hv"));
 C("same state transport used",I.source.includes("motif_state_add C i k a d")&&I.source.includes("motif_state_value C i k a"));
 C("no copied private supplier proof",I.reuse.literal_private_declaration_copies.length===0);
 for(const [kind,D,WK] of [["project",I.contracts,"whole_suppliers"],["SDK",I.standard,"whole_sources"]]){
  for(const w of D[WK])C(kind+" whole "+w.module,E(H.textPin(w.full_source_utf8),w.source));
  for(const r of D.contracts){const w=D[WK].find(w=>w.source.git_blob===r.source.git_blob);C(kind+" extent "+r.qualified_name,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);C(kind+" header "+r.qualified_name,r.full_declaration.startsWith(r.full_header)&&E(H.textPin(r.full_header),r.header_identity));C(kind+" body "+r.qualified_name,E(H.textPin(r.full_declaration),r.declaration_identity));C(kind+" byte extent "+r.qualified_name,H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);}
 }
 C("fifteen project contracts",I.contracts.contracts.length===15&&I.contracts.whole_suppliers.length===8);
 C("eight complete SDK contracts",I.standard.contracts.length===8&&I.standard.whole_sources.length===6);
 const names=I.closure.nodes.map(n=>n.module);
 C("31 distinct closure nodes",names.length===31&&new Set(names).size===31);C("topological order",E(names,I.closure.topological_order));
 let accepted=0,pending=0;
 for(const n of I.closure.nodes){
  C("whole node "+n.module,E(H.textPin(n.full_source_utf8),n.source));
  const imports=(n.full_source_utf8.match(/^import .+$/gm)||[]).map(s=>s.slice(7));C("imports "+n.module,E(imports,n.imports));
  if(n.module===I.closure.root){C("own pending",n.object===null&&E(n.source,I.source_pin));continue;}
  if(n.module==="P196.OriginalMotifPositiveMass"){pending++;C("pending parent exact",n.object===null&&E(n.source,I.parent_api.subject.source)&&E(n.driver,I.parent_api.subject.driver));C("pending parent API/peer pins",E(n.API,I.parent_api_pin)&&E(n.peer,I.parent_peer_pin));C("pending parent peer subject",E(I.parent_peer.subject.source,n.source)&&E(I.parent_peer.subject.driver,n.driver)&&E(I.parent_peer.subject.API,n.API));continue;}
  accepted++;const j=I.providers.providers.findIndex(r=>r.module===n.module),r=I.providers.providers[j];C("actual source "+n.module,!!r&&E(r.source,n.source));C("actual object "+n.module,!!r&&E(r.object,n.object));C("actual row "+n.module,E(n.qualification.path,["providers",j]));
 }
 C("29 qualified and one pending parent",accepted===29&&pending===1);
 for(const e of I.closure.edges)C("edge "+e.from+"->"+e.to,names.indexOf(e.to)>=0&&names.indexOf(e.to)<names.indexOf(e.from));
 C("current127/current1033",I.providers.providers.length===127&&I.current.excluded_source_ids.length===1033);
 C("own and parent unconsumed",!I.current.excluded_source_ids.includes(I.source_pin.git_blob)&&!I.current.excluded_source_ids.includes(I.parent_api.subject.source.git_blob));
 C("whole source addition",I.addition.sources[0].before.whole_utf8===""&&I.addition.sources[0].after.whole_utf8===I.source&&E(I.addition.sources[0].after.pin,I.source_pin));
 C("whole driver addition",I.addition.drivers[0].before.whole_utf8===""&&I.addition.drivers[0].after.whole_utf8===I.driver&&E(I.addition.drivers[0].after.pin,I.driver_pin));
 C("Native11 zero source/type entries",I.preentry.counts.source_entries===0&&I.preentry.counts.type_compiler_invocations===0&&I.preentry.counts.admissions===0);
 C("Native11 retains current authority",E(I.preentry.retained_authority.actual127,I.provider_pin)&&E(I.preentry.retained_authority.current1033,I.current_pin));
 return {schema:"P196_ORIGINAL_MOTIF_HIGH_WINDOW_STATIC_CHECKS_V1",status:R.every(r=>r.ok)?"PASS":"FAIL",checks:R,counts:{comparisons:R.length,findings:R.filter(r=>!r.ok).length},execution:{source_invocations:0,type_invocations:0,provider_invocations:0,original_endpoint_requests:0}};
}
