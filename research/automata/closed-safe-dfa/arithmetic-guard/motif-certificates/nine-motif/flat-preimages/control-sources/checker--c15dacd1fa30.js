function(I,H){
 const rows=[],same=(a,b)=>H.equal(a,b),check=(ok,label)=>rows.push({label,ok:!!ok}),hash=(s,p)=>same(H.textPin(s),p);
 const S=I.source,D=I.driver,A=I.subject,C=I.docs;
 check(hash(S,A.source),"complete source identity");check(hash(D,A.driver),"complete driver identity");
 check(!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(S),"ordinary complete source");
 const audit=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 check(same(audit(S),C.TYPES.ordered_axiom_audits),"source audit order");check(same(audit(D),C.TYPES.ordered_axiom_audits),"driver audit order");
 check(C.DECLARATIONS.declarations.length===10,"ten complete declarations");check(C.DECLARATIONS.declarations.filter(x=>x.private).length===8,"eight private adapters");check(C.TYPES.types.length===2,"two complete public types");
 for(const d of C.DECLARATIONS.declarations){
  const p="declaration "+d.name;
  check(S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration,p+" full extent");
  check(hash(d.full_declaration,d.declaration_identity),p+" declaration identity");check(hash(d.full_header,d.header_identity),p+" header identity");
  check(d.full_declaration.startsWith(d.full_header),p+" header prefix");
  check(H.textPin(S.slice(0,d.source_start_utf16)).bytes===d.source_start_byte,p+" UTF8 start");
  check(H.textPin(S.slice(0,d.source_end_utf16)).bytes===d.source_end_byte,p+" UTF8 end");
  check(same(d.source,A.source),p+" source owner");
 }
 const expectedRHS=["flat_nine_preimage hp","nine_flat_gain_preimage e hInput hOutput hflat hbridge"];
 for(const t of C.TYPES.types){
  const d=C.DECLARATIONS.declarations.find(d=>d.name===t.name),p="type "+t.name;
  check(!!d&&!d.private,p+" public declaration");check(t.complete_source_type===d.full_header,p+" full source type");
  check(S.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type,p+" source header extent");
  check(D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example,p+" complete example");
  check(hash(t.complete_imported_type,t.type_identity),p+" complete type identity");check(hash(t.complete_imported_example,t.example_identity),p+" example identity");
  check(t.complete_driver_header===d.full_header.replace(/^theorem\s+\S+/,"example"),p+" complete context type");
  check(t.complete_driver_RHS===expectedRHS[t.index],p+" every explicit argument applied");
  check(t.complete_imported_example===t.complete_driver_header+" := "+t.complete_driver_RHS,p+" exact example composition");
  check(H.textPin(D.slice(0,t.driver_start_utf16)).bytes===t.driver_start_byte,p+" UTF8 start");check(H.textPin(D.slice(0,t.driver_end_utf16)).bytes===t.driver_end_byte,p+" UTF8 end");
  const raw=t.complete_source_type.replace(/^theorem\s+\S+\s*/,"");let dep=0,pos=-1;
  for(let j=0;j<raw.length;j++){if("({[".includes(raw[j]))dep++;else if(")}]".includes(raw[j]))dep--;else if(raw[j]===":"&&dep===0){pos=j;break;}}
  check(pos>=0,p+" binder delimiter");check(("∀ "+raw.slice(0,pos).trim()+","+raw.slice(pos+1)).replace(/\s+/g,"")===t.complete_imported_type.replace(/\s+/g,""),p+" every quantified token");
 }
 const N=C.CLOSURE.nodes,M=new Map(N.map(n=>[n.module,n])),P=I.providers.providers;
 check(N.length===26,"26 complete modules");check(M.size===26,"unique module cone");check(P.length===173,"current173 providers");
 check(N.filter(n=>n.status==="ACTUAL173_QUALIFIED_PROVIDER").length===25,"25 qualified imports");check(N.filter(n=>n.status==="PENDING_REVIEWED_PARENT").length===0,"zero pending imports");
 for(const n of N){
  const p="module "+n.module;
  check(hash(n.full_source_utf8,n.source),p+" full source identity");
  const im=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  check(same(im,n.imports),p+" literal imports");check(C.CLOSURE.topological_order[n.index]===n.module,p+" topological index");
  for(const m of im.filter(x=>x.startsWith("P196."))){check(M.has(m),p+" included "+m);check(M.get(m)?.index<n.index,p+" ordered "+m);}
  if(n.status==="ACTUAL173_QUALIFIED_PROVIDER"){
   const q=n.qualification,k=q.path[1],r=P[k];
   check(Number.isInteger(k)&&k>=0&&k<173,p+" valid row");check(r?.module===n.module,p+" actual module");
   check(same(r,q.complete_original_scope),p+" complete original scope");check(same(r?.source,n.source),p+" actual source");check(same(r?.object,n.object),p+" retained object");
   check(same(q.authority,C.CLOSURE.current_authority.providers),p+" current authority");
  }else check(n.module===A.module&&n.object===null,p+" own uncompiled");
 }
 for(const [tag,sdk]of[["CONTRACTS",false],["SDK",true]]){
  const w=new Map(C[tag].whole_sources.map(x=>[x.module,x]));
  for(const s of w.values())check(hash(s.full_source_utf8,s.source),tag+" whole "+s.module);
  for(const d of C[tag].contracts){
   const s=w.get(d.module),p=tag+" "+d.qualified_name;
   check(!!s,p+" owner");check(same(d.source,s.source),p+" source identity");
   check(s.full_source_utf8.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration,p+" full declaration");
   check(d.full_declaration.startsWith(d.full_header),p+" complete header");
   check(hash(d.full_header,d.header_identity),p+" header identity");check(hash(d.full_declaration,d.declaration_identity),p+" declaration identity");
   check(H.textPin(s.full_source_utf8.slice(0,d.source_start_utf16)).bytes===d.source_start_byte,p+" UTF8 start");
   check(H.textPin(s.full_source_utf8.slice(0,d.source_end_utf16)).bytes===d.source_end_byte,p+" UTF8 end");
   if(sdk)check(d.official_url.startsWith("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/")||d.official_url.startsWith("https://github.com/leanprover/lean4/blob/v4.19.0/src/"),p+" exact official release");
   else check(same(d.current_qualification,M.get(d.module).qualification),p+" complete current owner");
  }
 }
 check(C.CONTRACTS.contracts.length===15&&C.CONTRACTS.whole_sources.length===4,"15 project contracts in four whole owners");
 check(C.SDK.contracts.length===20&&C.SDK.whole_sources.length===8,"20 SDK contracts in eight whole owners");
 check(C.SDK.contracts.find(d=>d.qualified_name==="List.mem_cons").full_header.startsWith("@[simp] theorem mem_cons"),"complete mem_cons leading attribute");
 check(C.SDK.contracts.find(d=>d.qualified_name==="Option.toList").full_header.startsWith("@[inline]"),"complete Option.toList leading attribute");
 for(const w of C.SDK.default_import_route.whole_route_sources)check(hash(w.full_source_utf8,w.source),"SDK default import whole "+w.module);
 for(const r of C.REUSE.segments){
  check(S.slice(r.subject_start_utf16,r.subject_end_utf16)===r.full_segment_utf8,"literal subject "+r.name);
  check(I.donorSources[r.donor_module].slice(r.donor_start_utf16,r.donor_end_utf16)===r.full_segment_utf8,"literal donor "+r.name);
  check(hash(r.full_segment_utf8,r.identity),"segment identity "+r.name);
 }
 for(const w of C.REUSE.whole_donor_sources)check(hash(w.full_source_utf8,w.source),"complete donor "+w.module);
 check(!N.some(n=>n.module==="P196.OriginalMotifNineCoreBirth"),"local path adapter does not add uncompiled donor import");
 check(C.QUALIFICATION.qualified_parent_rows.length===25,"qualified scope count");check(C.QUALIFICATION.pending_parent_rows.length===0,"pending scope count");
 for(const q of C.QUALIFICATION.qualified_parent_rows){const r=P[q.path[1]];check(r?.module===q.module&&same(r,q.complete_original_scope),"qualified current row "+q.module);}
 check(C.ADDITION.before.full_source_utf8===""&&C.ADDITION.before.full_driver_utf8==="","complete empty addition baseline");
 check(C.ADDITION.after.full_source_utf8===S&&C.ADDITION.after.full_driver_utf8===D,"complete addition bytes");
 check(C.SOURCE_PACKET.full_source_utf8===S&&C.SOURCE_PACKET.full_driver_utf8===D,"complete source packet bytes");
 check(C.WORK.source_compiler_invocations===undefined&&C.WORK.execution.source_compiler===0,"no claimed native/source invocation");
 return{schema:"finite_static_source_type_API_checks_v1",subject:A,comparisons:rows.length,checks:rows,findings:rows.filter(x=>!x.ok).map(x=>x.label),scope:"Pure exact bytes, full types, extents, imports, credited reuse and actual owner scopes. No Lean compilation, theorem evaluation, native admission, or grid execution.",source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0};
}
