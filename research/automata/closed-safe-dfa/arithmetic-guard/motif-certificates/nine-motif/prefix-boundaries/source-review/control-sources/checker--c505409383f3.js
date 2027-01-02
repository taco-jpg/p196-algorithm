function review(input,rawByBlob,H){
 const checks=[],findings=[];
 const check=(topic,label,a,b)=>{const ok=H.equal(a,b);checks.push({topic,label,ok});if(!ok)findings.push({topic,label,actual:a,expected:b});};
 const yes=(topic,label,v)=>check(topic,label,!!v,true);
 const d={};for(const[k,p]of Object.entries(input.documents)){const raw=rawByBlob[p.git_blob];yes("whole bytes",k+" present",typeof raw==="string");if(typeof raw!=="string")continue;check("whole bytes",k+" identity",H.textPin(raw),p);d[k]=raw;}
 const a=JSON.parse(d.API),g=JSON.parse(d.CLOSURE),providers=JSON.parse(d.PROVIDERS).providers,data=JSON.parse(d.DATA),sdk=JSON.parse(d.SDK),author=JSON.parse(d.AUTHOR_CHECKS);
 check("subject","source pin",a.subject.source,input.documents.SOURCE);check("subject","driver pin",a.subject.driver,input.documents.DRIVER);
 check("subject","complete source",a.subject.full_source_utf8,d.SOURCE);check("subject","complete driver",a.subject.full_driver_utf8,d.DRIVER);
 check("subject","uncompiled status",a.status,"SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING");
 check("scope","no source calls",a.verification.source_compiler_invocations,0);check("scope","no imported calls",a.verification.imported_driver_invocations,0);
 const decl=a.complete_declarations,pub=decl.filter(r=>!r.private);
 check("declarations","all22",decl.length,22);check("declarations","public6",pub.length,6);
 check("declarations","literal source names",[...d.SOURCE.matchAll(/^(?:private )?(?:theorem|def) ([^\s({:]+)/gm)].map(m=>m[1]),decl.map(r=>r.name));
 for(const r of decl){
  check("declarations",r.name+" slice",d.SOURCE.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  check("declarations",r.name+" start byte",H.utf8(d.SOURCE.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  check("declarations",r.name+" end byte",H.utf8(d.SOURCE.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  check("declarations",r.name+" identity",H.textPin(r.full_declaration),r.declaration_identity);
  yes("declarations",r.name+" full header start",r.full_declaration.startsWith(r.full_header));
  check("declarations",r.name+" source",r.source,input.documents.SOURCE);
 }
 const oldNames=[...d.OLD_BOUNDARY.matchAll(/^(?:private )?(?:theorem|def) ([^\s({:]+)/gm)].map(m=>m[1]);
 check("historical reuse","nine prior names",oldNames.length,9);
 for(const n of oldNames){const r=decl.find(x=>x.name===n);yes("historical reuse",n+" whole declaration literal",!!r&&d.OLD_BOUNDARY.includes(r.full_declaration));}
 const removed=d.SOURCE.replace("#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition\n","").replace("#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic\n","");
 check("audit-only successor","whole predecessor",removed,d.PREVIOUS_SOURCE);
 const audit=s=>[...s.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
 const names=pub.map(r=>a.subject.namespace+"."+r.name);
 check("public types","source audit order",audit(d.SOURCE),names);check("public types","driver audit order",audit(d.DRIVER),names);
 check("public types","API source audit names",a.ordered_source_axiom_audits,names);check("public types","API driver audit names",a.ordered_imported_axiom_audits,names);
 const compact=s=>s.replace(/\s+/g," ").trim();
 function fullType(h,name){
  const s=h.replace(new RegExp("^(?:private )?(?:theorem|def) "+name+"\\s*"),"");
  let level=0,colon=-1;for(let i=0;i<s.length;i++){if("({[".includes(s[i]))level++;else if(")}]".includes(s[i]))level--;else if(s[i]===":"&&level===0){colon=i;break;}}
  if(colon<0)throw Error("type colon "+name);const bind=s.slice(0,colon).trim(),out=s.slice(colon+1).trim();return bind?"∀ "+bind+", "+out:out;
 }
 for(let i=0;i<pub.length;i++){
  const p=a.public_types[i],r=pub[i];check("public types",r.name+" header",p.complete_source_type,r.full_header);
  check("public types",r.name+" complete binder/conclusion",compact(p.complete_imported_type),compact(fullType(r.full_header,r.name)));
  check("public types",r.name+" full driver example",d.DRIVER.slice(p.driver_start_utf16,p.driver_end_utf16),p.complete_imported_example);
  check("public types",r.name+" expected example",p.complete_imported_example,"example : "+p.complete_imported_type+" :=\n  @"+names[i]);
  check("public types",r.name+" type digest",H.textPin(p.complete_imported_type),p.type_identity);
  check("public types",r.name+" example digest",H.textPin(p.complete_imported_example),p.example_identity);
 }
 const graphMap=new Map(g.nodes.map(n=>[n.module,n]));
 check("closure","40 qualified",g.nodes.length,40);check("closure","no pending",g.counts.pending_parents,0);check("closure","own exact",g.own.source,input.documents.SOURCE);
 const seen=new Set();for(const n of g.nodes){
  const ix=n.authority_row,row=providers[ix];yes("closure",n.module+" valid index",Number.isInteger(ix)&&ix>=0);
  check("closure",n.module+" module owner",row?.module,n.module);check("closure",n.module+" source owner",row?.source,n.source);
  check("closure",n.module+" object owner",row?.object,n.object);check("closure",n.module+" whole row",row,n.qualification.row);
  check("closure",n.module+" row locator",n.qualification.path,["providers",ix]);check("closure",n.module+" authority",n.qualification.authority,input.documents.PROVIDERS);
  check("closure",n.module+" whole source hash",H.textPin(n.full_source_utf8),n.source);check("closure",n.module+" imports",row?.imports,n.imports);
  check("closure",n.module+" literal imports",[...n.full_source_utf8.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),n.imports);
  yes("closure",n.module+" topological parents",n.imports.every(p=>!p.startsWith("P196.")||seen.has(p)));seen.add(n.module);
 }
 check("closure","source sole import",[...d.SOURCE.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.OriginalMotifNineReturnSigns"]);
 check("closure","topological own last",g.topological_order.at(-1),a.subject.module);
 for(const r of a.direct_defining_contracts){const n=graphMap.get(r.module);yes("contracts",r.qualified_name+" qualified owner",!!n);if(!n)continue;check("contracts",r.qualified_name+" source",r.source,n.source);check("contracts",r.qualified_name+" full defining body",n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);check("contracts",r.qualified_name+" full header identity",H.textPin(r.full_header),r.header_identity);check("contracts",r.qualified_name+" full declaration identity",H.textPin(r.full_declaration),r.declaration_identity);}
 for(const s of a.whole_direct_project_owners){check("contracts",s.module+" whole owner hash",H.textPin(s.full_source_utf8),s.source);check("contracts",s.module+" qualified whole owner",s.full_source_utf8,graphMap.get(s.module)?.full_source_utf8);}
 for(const r of a.literal_qualified_private_reuse){const own=decl.find(x=>x.name===r.name);check("literal donors",r.name+" own whole body",own.full_declaration,r.full_declaration);check("literal donors",r.name+" donor extent",d.DONOR.slice(r.donor_start_utf16,r.donor_end_utf16),r.full_declaration);check("literal donors",r.name+" body identity",H.textPin(r.full_declaration),r.identity);}
 const added=a.standard_library.whole_added_owner;
 check("SDK","official SimpLemmas whole source",added.full_source_utf8,d.OFFICIAL_SIMP);check("SDK","official SimpLemmas hash",H.textPin(d.OFFICIAL_SIMP),added.source);
 for(const r of a.standard_library.exact_added_Bool_contracts){check("SDK",r.name+" literal full declaration",d.OFFICIAL_SIMP.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);yes("SDK",r.name+" header start",r.full_declaration.startsWith(r.full_header));}
 yes("SDK","left-associative Bool.and notation",d.OFFICIAL_NOTATION.includes('infixl:35 " && " => and'));
 check("SDK","inherited exact SDK",a.standard_library.inherited_source_packet,input.documents.SDK);
 for(const s of sdk.whole_sources)check("SDK inherited",s.module+" whole hash",H.textPin(s.full_source_utf8),s.source);
 for(const r of sdk.contracts){const s=sdk.whole_sources.find(s=>s.module===r.module);yes("SDK inherited",r.qualified_name+" owner",!!s);if(s)check("SDK inherited",r.qualified_name+" literal full body",s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);}
 check("P53 saved data","exact period",data.cycle.period,12);check("P53 saved data","saved width",data.cycle.length,59);
 check("P53 saved data","13 existing prefixes",data.cycle.prefixes.length,13);check("P53 saved data","12 existing traces",data.cycle.edges.length,12);
 check("P53 saved data","original Transition source",data.original_transition_source,graphMap.get("P196.Agent107FoldedTransducer.Agent107TransducerDefs").source.git_blob);
 check("P53 saved data","original PairPath source",data.original_pairpath_source,graphMap.get("P196.OriginalForwardImage.TransducerLists").source.git_blob);
 const rows=data.cycle.prefixes.map(xs=>xs.slice(0,53)),traces=data.cycle.edges.map(e=>e.states.slice(1,54)),cuts=data.cycle.edges.map(e=>e.states[53]);
 const nat=xs=>"["+xs.join(", ")+"]",state=s=>"⟨"+[s.overflow,s.low,s.high,s.delay,s.started?"true":"false"].join(", ")+"⟩";
 const expected={p53Rows:"private def p53Rows : List (List Nat) := [\n"+rows.map(nat).join(",\n")+"\n]",
 p53Traces:"private def p53Traces : List (List State) := [\n"+traces.map(xs=>"["+xs.map(state).join(", ")+"]").join(",\n")+"\n]",
 p53Cuts:"private def p53Cuts : List State := ["+cuts.map(state).join(", ")+"]",
 p53Growth:"private def p53Growth (n : Nat) : Nat := "+nat(data.calendar)+".getD n 0"};
 for(const[n,v]of Object.entries(expected))check("literal projection",n+" complete existing-table projection",decl.find(r=>r.name===n).full_declaration,v);
 for(let j=0;j<12;j++){check("literal projection","phase"+j+" 53 stored successor states",traces[j].length,53);check("literal projection","phase"+j+" final cut is trace end",traces[j][52],cuts[j]);check("literal projection","phase"+j+" literal input row",data.cycle.edges[j].input.slice(0,53),rows[j]);check("literal projection","phase"+j+" literal output row",data.cycle.edges[j].output.slice(0,53),rows[j+1]);}
 check("literal projection","first/last literal prefix",rows[0],rows[12]);yes("literal projection","all13 width53",rows.every(r=>r.length===53));
 const built=eval("("+d.GENERATOR+")")(d.OLD_BOUNDARY,data);check("generator","complete projection source",built.source,d.SOURCE);
 check("saved author result","subject",author.subject,input.documents.SOURCE);check("saved author result","API",author.API,input.documents.API);check("saved author result","843 comparisons",author.comparisons,843);check("saved author result","zero mismatches",author.mismatches,0);
 yes("scope","no forbidden proof oracle",!/\b(sorry|admit|unsafe|axiom|native_decide)\b/.test(d.SOURCE));
 yes("scope","no old Multiwall import",!/^import .*Multiwall/m.test(d.SOURCE));yes("scope","no full Valid replay",!/\bvalid_(?:0|1|138)\b/.test(d.SOURCE));
 yes("scope","full cap return expressly excluded",a.mathematical_scope.not_asserted.includes("A complete MotifEdge or terminal right-cap cycle"));
 return {schema:"p196.independent-P53-projection-static-review.v1",subject:{source:input.documents.SOURCE,driver:input.documents.DRIVER,API:input.documents.API},comparisons:checks.length,checks,findings,scope:"Whole source/type/current-owner/literal-data projection review. Saved author arithmetic checks are read, not rerun. No transition grid, Lean source replay, or native endpoint evaluation.",execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,transition_evaluations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0}};
}
