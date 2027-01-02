function checkFourCanonicalAPI(D,H) {
 const checks=[],findings=[];const ck=(topic,label,ok)=>{checks.push({topic,label,pass:!!ok});if(!ok)findings.push({topic,label});};
 const eq=(a,b)=>H.equal(a,b),norm=s=>s.replace(/\s+/g," ").trim(),get=p=>D.documents[typeof p==="string"?p:p.git_blob].data;
 const imports=s=>[...H.maskLean(s).matchAll(/^import[ \t]+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const audits=s=>[...H.maskLean(s).matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z0-9_.']+)[ \t]*$/gm)].map(m=>m[1]);
 const sorted=x=>x.map(v=>JSON.stringify(v)).sort();
 const pin=(t,l,s,p)=>ck(t,l,eq(H.textPin(s),p));
 const decl=(t,l,r,s,p)=> {
  ck(t,l+".source",eq(r.source,p));ck(t,l+".slice",s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(t,l+".header",r.full_declaration.startsWith(r.full_header));
  ck(t,l+".bytes",H.utf8(s.slice(0,r.source_start_utf16)).length===r.source_start_byte&&H.utf8(s.slice(0,r.source_end_utf16)).length===r.source_end_byte);
  pin(t,l+".header_identity",r.full_header,r.header_identity);pin(t,l+".declaration_identity",r.full_declaration,r.declaration_identity);
 };
 for(const [sha,w]of Object.entries(D.documents)){pin("source_and_driver","document."+sha,w.raw,w.pin);ck("source_and_driver","json."+sha,eq(JSON.parse(w.raw),w.data));}
 const primary=get(D.primary),apis=D.apis.map(p=>get(p)),P=get(primary.current_authority.providers);
 ck("source_and_driver","exact_subject_count",apis.length===3&&primary.subjects.length===3);ck("qualification","actual229_count",P.providers.length===229);
 const original=get(D.original_packet),inverse=get(D.driver_inverse),bodyPeer=get(D.body_peer);
 ck("semantic_scope","retained_body_peer_closed",bodyPeer.comparisons===85&&bodyPeer.topics===8&&bodyPeer.findings.length===0);
 const totals={declarations:0,public_types:0,theorem_types:0,audits:0,project_contracts:0};
 for(let ai=0;ai<apis.length;ai++) {
  const A=apis[ai],name=A.subject.module,src=A.full_source_utf8,drv=A.complete_public_type_driver.full_driver_utf8;
  const dec=get(A.complete_declarations),types=get(A.full_type_packet),contracts=get(A.used_defining_contracts.document),closure=get(A.dependency_closure),qual=get(A.current_qualification),subject=primary.subjects[ai];
  const orig=original.modules.find(m=>m.source_pin===A.subject.source.git_blob),change=inverse.rows.find(m=>m.module===name);
  ck("source_and_driver",name+".primary",eq(subject.source,A.subject.source)&&eq(subject.driver,A.subject.driver)&&eq(subject.API,D.apis[ai])&&eq(subject.closure,A.dependency_closure));
  pin("source_and_driver",name+".source",src,A.subject.source);pin("source_and_driver",name+".driver",drv,A.subject.driver);
  ck("source_and_driver",name+".original_source",src===orig.source&&A.subject.source.git_blob===orig.source_pin);
  let forward=orig.driver;for(const e of [...change.edits].sort((a,b)=>b.offset-a.offset)){ck("source_and_driver",name+".edit_"+e.offset,forward.slice(e.offset,e.offset+e.before.length)===e.before);forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);}
  ck("source_and_driver",name+".forward_inverse",forward===drv);
  let back=drv;for(const e of change.edits){ck("source_and_driver",name+".inverse_unique_"+e.offset,back.split(e.after).length===2);back=back.replace(e.after,e.before);}
  ck("source_and_driver",name+".backward_inverse",back===orig.driver);
  const forbidden=/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b|^#eval\b/m;
  ck("source_and_driver",name+".no_escape",!forbidden.test(H.maskLean(src))&&!forbidden.test(H.maskLean(drv)));
  ck("source_and_driver",name+".namespace",src.includes("namespace "+name+"\n"));
  const parsed=H.contractDeclarations(src);
  ck("declarations",name+".complete_count",parsed.length===dec.declarations.length&&parsed.length===A.counts.declarations);
  ck("declarations",name+".API_literal",eq(A.own_declarations,dec.declarations));
  for(let i=0;i<parsed.length;i++){const p=parsed[i],r=dec.declarations[i];decl("declarations",name+"."+r.name,r,src,A.subject.source);
   ck("declarations",name+"."+r.name+".extracted",p.name===r.name&&p.private===r.private&&p.full_header===r.full_header&&p.full_declaration===r.full_declaration&&p.source_start_utf16===r.source_start_utf16&&p.source_end_utf16===r.source_end_utf16);
   ck("declarations",name+"."+r.name+".namespace",r.namespace===name&&r.qualified_name===name+"."+r.name);}
  const pub=dec.declarations.filter(r=>!r.private),ts=types.types;
  ck("public_types",name+".public_coverage",eq(pub.map(r=>r.name),ts.map(r=>r.name))&&ts.length===A.counts.full_public_types);
  ck("public_types",name+".API_literal",eq(A.public_types,ts)&&eq(A.complete_public_type_driver.types,ts));
  ck("public_types",name+".all_examples",[...H.maskLean(drv).matchAll(/^example\b/gm)].length===ts.length);
  for(const t of ts){const r=pub.find(r=>r.name===t.name),l=name+"."+t.name;
   ck("public_types",l+".source_header",t.complete_source_type===r.full_header&&src.slice(t.source_start_utf16,t.source_end_utf16)===r.full_header);
   ck("public_types",l+".driver_slice",drv.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example&&t.complete_imported_example.startsWith(t.complete_imported_header));
   ck("public_types",l+".bytes",H.utf8(src.slice(0,t.source_start_utf16)).length===t.source_start_byte&&H.utf8(src.slice(0,t.source_end_utf16)).length===t.source_end_byte&&H.utf8(drv.slice(0,t.driver_start_utf16)).length===t.driver_start_byte&&H.utf8(drv.slice(0,t.driver_end_utf16)).length===t.driver_end_byte);
   pin("public_types",l+".source_type",t.complete_source_type,t.source_type_identity);pin("public_types",l+".imported_type",t.complete_imported_type,t.type_identity);pin("public_types",l+".example",t.complete_imported_example,t.example_identity);
   if(t.kind==="COMPLETE_THEOREM_TYPE_EXAMPLE"){const st=H.typeFromHeader(r.full_header),dt=H.typeFromHeader(t.complete_imported_header.replace(/^example\b/,"theorem imported"));
    ck("public_types",l+".complete_type",norm(st)===norm(dt)&&norm(st)===norm(t.complete_imported_type)&&norm(st)===norm(t.declaration_quantified_type));
    ck("public_types",l+".audit_name",t.source_axiom_audit==="#print axioms "+t.name&&t.fully_qualified_axiom_audit==="#print axioms "+t.qualified_name);totals.theorem_types++;}
   else if(t.kind==="SUPPORT_STRUCTURE_TYPE_EXAMPLE")ck("public_types",l+".support",t.name==="Cell"&&r.kind==="structure"&&t.complete_imported_type==="Type"&&t.complete_imported_example==="example : Type := Cell"&&r.full_declaration.includes("deriving DecidableEq"));
   else if(t.kind==="SUPPORT_FUNCTION_TYPE_EXAMPLE")ck("public_types",l+".support",t.name==="cell"&&r.full_header==="def cell (a b l h : Nat) : Cell"&&t.complete_imported_type==="Nat → Nat → Nat → Nat → Cell"&&t.complete_imported_example==="example : Nat → Nat → Nat → Nat → Cell := cell");
   else ck("public_types",l+".recognized_kind",false);
  }
  const sa=audits(src),da=audits(drv);
  ck("public_types",name+".source_audits",eq(sa.map(n=>name+"."+n),A.ordered_axiom_audits));
  ck("public_types",name+".driver_audits",eq(da,A.ordered_axiom_audits)&&da.length===A.counts.axiom_audits);
  ck("contracts",name+".API_literal",eq(A.direct_defining_contracts,contracts.contracts)&&contracts.contracts.length===A.counts.project_contracts);
  for(const w of contracts.whole_sources)pin("contracts",name+".whole."+w.module,w.full_source_utf8,w.source);
  for(const r of contracts.contracts){const w=contracts.whole_sources.find(w=>w.module===r.module&&eq(w.source,r.source));ck("contracts",name+"."+r.qualified_name+".owner",!!w);if(w)decl("contracts",name+"."+r.qualified_name,r,w.full_source_utf8,w.source);const n=closure.nodes.find(n=>n.module===r.module);ck("contracts",name+"."+r.qualified_name+".closure",!!n&&eq(n.source,r.source));}

  ck("qualification",name+".authority",eq(A.current_authority,primary.current_authority)&&eq(closure.current_authority,primary.current_authority));
  const nodes=new Map(closure.nodes.map(n=>[n.module,n])),topo=new Map(closure.topological_order.map((n,i)=>[n,i]));
  ck("closure",name+".complete_nodes",nodes.size===closure.nodes.length&&nodes.size===A.counts.closure_modules&&eq([...nodes.keys()].sort(),[...topo.keys()].sort()));
  const pe=[],se=[];let qualified=0,pending=0,own=0;
  for(const n of closure.nodes){pin("closure",name+".node."+n.module,n.full_source_utf8,n.source);ck("closure",name+".imports."+n.module,eq(imports(n.full_source_utf8),n.imports));
   for(const to of n.imports){if(to.startsWith("P196.")){pe.push({from:n.module,to});ck("closure",name+".topology."+n.module+"->"+to,nodes.has(to)&&topo.get(to)<topo.get(n.module));}else se.push({from:n.module,to,status:"LEAN_4_19_STDLIB"});}
   if(n.status==="ACTUAL229_QUALIFIED_EXACT_SOURCE_OBJECT"){qualified++;const q=n.qualification,row=P.providers[q.provider_index];ck("qualification",name+".provider."+n.module,!!row&&eq(q.provider_row,row)&&eq(q.providers,primary.current_authority.providers)&&eq(n.source,row.source)&&eq(n.object,row.object)&&eq(n.imports,row.imports)&&row.module===n.module);}
   else if(n.status==="REVIEWED_PENDING_SOURCE_AND_IMPORTED_TYPE_NATIVE"){pending++;ck("qualification",name+".pending."+n.module,!n.object&&n.qualification?.source&&eq(n.source,n.qualification.source));
    const pa=apis.find(a=>a.subject.module===n.module);if(pa)ck("qualification",name+".pending_API."+n.module,eq(n.qualification.API,D.apis[apis.indexOf(pa)])&&eq(n.qualification.closure,pa.dependency_closure)&&eq(n.qualification.driver,pa.subject.driver));
    else ck("qualification",name+".failed_budget_not_admitted",n.module==="P196.OriginalMotifScalarBoundaryReturnBudget"&&n.source.git_blob==="b032298803ab699689d6ec3a17e48e74a085523a");}
   else if(n.status==="OWN_SOURCE_ONLY_UNCOMPILED"){own++;ck("qualification",name+".own",n.module===name&&eq(n.source,A.subject.source)&&!n.object);}
   else ck("qualification",name+".recognized_status."+n.module,false);
  }
  ck("closure",name+".all_edges",eq(sorted(closure.edges),sorted(pe)));ck("closure",name+".all_standard_edges",eq(sorted(closure.standard_edges),sorted(se)));
  ck("qualification",name+".counts",qualified===A.counts.qualified_parents&&pending===A.counts.pending_parents&&own===1);
  ck("qualification",name+".qualification_lists",qual.qualified.length===qualified&&qual.pending.length===pending);
  for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","graph_enumerations","original_endpoint_requests","ref_mutations"])ck("semantic_scope",name+"."+k,A[k]===0);
  ck("semantic_scope",name+".native_pending",A.open_obligations.some(x=>/native|compilation/i.test(x)));
  totals.declarations+=dec.declarations.length;totals.public_types+=ts.length;totals.audits+=da.length;totals.project_contracts+=contracts.contracts.length;
 }
 const S=get(apis[0].standard_library_contracts.document);
 ck("SDK","shared_packet",apis.every(A=>eq(A.standard_library_contracts.document,apis[0].standard_library_contracts.document)&&eq(A.generated_SDK_bindings,S.generated_declaration_bindings)));
 ck("SDK","counts",S.contracts.length===101&&S.whole_sources.length===15&&S.generated_declaration_bindings.length===13);
 for(const w of S.whole_sources){pin("SDK","whole."+w.module,w.full_source_utf8,w.source);ck("SDK","official."+w.module,["https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/","https://github.com/leanprover/lean4/blob/v4.19.0/src/"].some(prefix=>w.official_url===prefix+w.module.replace(/\./g,"/")+".lean"));}
 for(let i=0;i<S.contracts.length;i++){const r=S.contracts[i],w=S.whole_sources.find(w=>eq(w.source,r.source));ck("SDK","contract."+i+".owner",!!w&&r.index===i&&w.module===r.module);if(w)decl("SDK","contract."+i,r,w.full_source_utf8,w.source);}
 for(let i=0;i<S.generated_declaration_bindings.length;i++){const g=S.generated_declaration_bindings[i];
  if(g.kind==="GENERATED_FROM_COMPLETE_DEFINING_CONTRACT"){const c=S.contracts[g.contract_index];ck("SDK","generated."+i,c&&eq(c.source,g.source)&&c.module===g.module&&c.name===g.parent);}
  else if(g.kind==="OWN_STRUCTURE_DERIVING_DECIDABLE_EQ"){const A=apis.find(a=>a.subject.module===g.subject),c=S.contracts[g.official_handler_contract_index];ck("SDK","generated."+i,!!A&&eq(A.subject.source,g.source)&&A.full_source_utf8.includes(g.complete_structure)&&eq(H.textPin(g.complete_structure),g.structure_identity)&&g.complete_structure.includes(g.exact_directive)&&c.qualified_name===g.official_handler&&eq(c.source,g.official_handler_source));}
  else if(g.kind==="GENERATED_CONSTRUCTOR"){const c=S.contracts[g.owner_contract_index];ck("SDK","generated."+i,c&&c.full_declaration===g.full_owner&&eq(c.source,g.source)&&g.name.startsWith("List.Mem."));}
  else ck("SDK","generated."+i,false);
 }
 const decide=S.decide_resolution;
 ck("SDK","ordinary_decide_owner",decide.correct_official_owner.git_blob==="a599dfc05b00e42c63ecd7398eb9a39140a891c0"&&S.whole_sources.some(w=>eq(w.source,decide.correct_official_owner))&&decide.ordinary_subject_syntax==="by decide"&&decide.native_decide_occurrences_in_subjects===0);
 ck("semantic_scope","exact_totals",totals.declarations===23&&totals.public_types===7&&totals.theorem_types===5&&totals.audits===5&&totals.project_contracts===32);
 return {schema:"P196_ROOT_FOUR_CANONICAL_API_CHECKS_V1",status:findings.length?"FINDINGS":"COMPLETE_STATIC_CANONICAL_REVIEW",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],checks,findings,totals,limitations:["Canonical review does not reproduce the author's earlier large-input checker reports.","Original FourClock API retains consumed failed ReturnBudget b032; an explicit fresh b747 effective-parent successor is required before native admission.","No source compilation, imported-driver compilation, graph evaluation, native gate, original endpoint, or reference mutation occurs."]};
}