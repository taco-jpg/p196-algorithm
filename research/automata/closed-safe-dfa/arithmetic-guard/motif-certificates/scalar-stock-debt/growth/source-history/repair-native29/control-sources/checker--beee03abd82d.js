
return function(I,H){
 const rows=[],eq=H.equal,p=H.textPin;
 const ck=(name,a,b)=>{const pass=eq(a,b);rows.push({name,pass,...(pass?{}:{actual:a,expected:b})});};
 const parse=s=>{const d=H.contractDeclarations(s);for(const t of I.oldAPI.public_types){const x=d.find(x=>x.name===t.name);const k=x.full_declaration.indexOf(" := by\n");if(k<0)throw Error("public delimiter");x.full_header=x.full_declaration.slice(0,k);}return d;};
 const ds=parse(I.source),before=parse(I.oldSource),dm=new Map(ds.map(d=>[d.name,d]));
 const A=I.API,own=A.subject.module;
 ck("whole fresh source",p(I.source),A.subject.source);ck("whole unchanged driver",p(I.driver),A.subject.driver);
 ck("whole source API",A.subject.full_source_utf8,I.source);ck("whole driver API",A.subject.full_driver_utf8,I.driver);
 ck("unchanged driver bytes",I.driver,I.oldAPI.subject.full_driver_utf8);
 ck("all declaration headers literal",ds.map(d=>d.full_header),before.map(d=>d.full_header));
 ck("exact changed declarations",ds.filter((d,i)=>d.full_declaration!==before[i].full_declaration).map(d=>d.name),I.changed);
 ck("source not already qualified",I.providers.providers.some(x=>eq(x.source,p(I.source))),false);
 ck("whole declarations source",I.D.full_source_utf8??I.D.whole_source_utf8,I.source);
 for(const d of I.D.declarations){const x=dm.get(d.name);ck("declaration exists "+d.name,!!x,true);if(!x)continue;
  ck("whole declaration "+d.name,d.full_declaration,x.full_declaration);ck("header "+d.name,d.full_header,x.full_header);ck("owner "+d.name,d.source,p(I.source));
  ck("exact span "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  ck("start byte "+d.name,p(I.source.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);ck("end byte "+d.name,p(I.source.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
  ck("header digest "+d.name,p(d.full_header),d.header_identity);ck("declaration digest "+d.name,p(d.full_declaration),d.declaration_identity);
 }
 for(const t of I.T.types){const d=dm.get(t.name),o=I.oldAPI.public_types.find(x=>x.name===t.name);
  ck("full public header "+t.name,t.complete_source_type,d.full_header);ck("full public header literal "+t.name,t.complete_source_type,o.complete_source_type);
  ck("imported type literal "+t.name,t.complete_imported_type,o.complete_imported_type);ck("imported example literal "+t.name,t.complete_imported_example,o.complete_imported_example);
  ck("example exact span "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  ck("public source span "+t.name,[t.source_start_utf16,t.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
  ck("public source owner "+t.name,t.source,p(I.source));ck("type digest "+t.name,p(t.complete_imported_type),t.type_identity);ck("example digest "+t.name,p(t.complete_imported_example),t.example_identity);
 }
 const audits=s=>(H.maskLean(s).match(/^#print axioms\s+\S+/gm)||[]).map(s=>s.replace(/^#print axioms\s+/,""));
 ck("ordered source audits",audits(I.source),A.ordered_axiom_audits);ck("ordered driver audits",audits(I.driver),A.ordered_axiom_audits);ck("type audit packet",I.T.ordered_axiom_audits,A.ordered_axiom_audits);
 for(const[kind,P]of [["project",I.C],["SDK",I.S]]){
  const W=new Map(P.whole_sources.map(w=>[w.module,w]));
  for(const w of W.values())ck(kind+" whole defining source "+w.module,p(w.full_source_utf8),w.source);
  for(const[xi,x]of P.contracts.entries()){const w=W.get(x.module),name=x.qualified_name||x.module+"#"+xi;ck(kind+" owner "+name,x.source,w.source);ck(kind+" defining body "+name,w.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);ck(kind+" header digest "+name,p(x.full_header),x.header_identity);ck(kind+" body digest "+name,p(x.full_declaration),x.declaration_identity);ck(kind+" start byte "+name,p(w.full_source_utf8.slice(0,x.source_start_utf16)).bytes,x.source_start_byte);ck(kind+" end byte "+name,p(w.full_source_utf8.slice(0,x.source_end_utf16)).bytes,x.source_end_byte);}
 }
 ck("all prior project contracts literal",I.C.contracts,I.oldContracts.contracts);ck("all prior SDK contracts literal",I.S.contracts.slice(0,I.oldSDK.contracts.length),I.oldSDK.contracts);
 const N=new Map(I.L.nodes.map(n=>[n.module,n])),OldN=new Map(I.oldClosure.nodes.map(n=>[n.module,n])),P=new Map(I.providers.providers.map((x,i)=>[x.module,{x,i}]));
 const imports=s=>(H.maskLean(s).match(/^import\s+\S+$/gm)||[]).map(s=>s.slice(7));const E=[],SE=[];let qcount=0,pcount=0;
 for(const n of N.values()){ck("whole graph source "+n.module,p(n.full_source_utf8),n.source);ck("exact imports "+n.module,imports(n.full_source_utf8),n.imports);for(const to of n.imports)(N.has(to)?E:SE).push({from:n.module,to});
  if(n.module===own){ck("own graph owner",n.source,p(I.source));ck("own no object",n.object,null);continue;}
  const old=OldN.get(n.module);ck("unchanged imported identity "+n.module,{source:n.source,object:n.object,imports:n.imports},{source:old.source,object:old.object,imports:old.imports});
  if(n.object){qcount++;const r=P.get(n.module);ck("qualified source "+n.module,n.source,r.x.source);ck("qualified object "+n.module,n.object,r.x.object);ck("whole original scope "+n.module,n.qualification.complete_original_scope,r.x);ck("qualified module path "+n.module,n.qualification.path,["providers",r.i]);}
  else{pcount++;ck("pending supplier no promotion "+n.module,n.qualification,old.qualification);ck("pending supplier API retained "+n.module,n.API,old.API);}
 }
 const sort=es=>es.map(e=>e.from+"->"+e.to).sort();ck("exact project graph",sort(I.L.edges),sort(E));ck("exact standard graph",sort(I.L.standard_edges),sort(SE));
 ck("qualified parent count",qcount,I.expectedQualified);ck("pending parent count",pcount,I.expectedPending);ck("module count",N.size,I.expectedQualified+I.expectedPending+1);
 const O=I.L.topological_order.map(x=>typeof x==="string"?x:x.module);for(const e of E)ck("topological order "+e.from+"->"+e.to,O.indexOf(e.to)<O.indexOf(e.from),true);
 const qs=I.Q.suppliers||I.Q.qualified_parent_rows;for(const x of qs){const n=N.get(x.module);ck("qualification owner "+x.module,x.source,n.source);ck("qualification object "+x.module,x.object,n.object);ck("qualification full scope "+x.module,x.qualification?.complete_original_scope||x.complete_original_scope,n.qualification?.complete_original_scope);}
 const W=I.R.whole_donors||I.R.whole_sources;for(const w of W)ck("whole literal donor "+w.module,p(w.full_source_utf8),w.source);
 if(I.R.adapters)for(const x of I.R.adapters){const w=W.find(w=>w.module===x.donor.module),d=dm.get(x.name);ck("donor body span "+x.name,w.full_source_utf8.slice(x.donor.source_start_utf16,x.donor.source_end_utf16),x.donor.full_declaration);ck("literal donor body "+x.name,d.full_declaration,x.donor.full_declaration);ck("current copied span "+x.name,I.source.slice(x.target.source_start_utf16,x.target.source_end_utf16),d.full_declaration);ck("current copied owner "+x.name,x.target.source,p(I.source));}
 if(I.R.records)for(const x of I.R.records){const w=W.find(w=>eq(w.source,x.donor_source)),d=dm.get(x.name);ck("donor body span "+x.name,w.full_source_utf8.slice(x.donor_extent.source_start_utf16,x.donor_extent.source_end_utf16),x.donor_extent.full_declaration);ck("literal donor body "+x.name,d.full_declaration,x.donor_extent.full_declaration);ck("current copied span "+x.name,I.source.slice(x.current_extent.source_start_utf16,x.current_extent.source_end_utf16),d.full_declaration);ck("current copied owner "+x.name,x.current_source,p(I.source));}
 const V=I.inverse;ck("inverse full prior source",V.before_full_source_utf8,I.oldSource);ck("inverse full fresh source",V.after_full_source_utf8,I.source);ck("inverse prior identity",V.subject.before,p(I.oldSource));ck("inverse fresh identity",V.subject.after,p(I.source));ck("inverse driver literal",V.subject.unchanged_driver,p(I.driver));ck("exact measured stdout",p(I.stdout),V.native_evidence.diagnostic);
 let f=I.oldSource;for(const x of V.changes){ck("forward region exists "+x.reason,f.includes(x.before_text),true);f=f.replace(x.before_text,x.after_text);}ck("whole inverse forward",f,I.source);
 let b=I.source;for(const x of [...V.changes].reverse()){ck("reverse region exists "+x.reason,b.includes(x.after_text),true);b=b.replace(x.after_text,x.before_text);}ck("whole inverse backward",b,I.oldSource);
 const after=I.Add.after;ck("whole source addition",after.full_source_utf8??after.source?.full_utf8??I.Add.complete_after?.source_utf8,I.source);ck("whole driver addition",after.full_driver_utf8??after.driver?.full_utf8??I.Add.complete_after?.driver_utf8,I.driver);
 ck("API declaration projection",A.own_declarations,I.D.declarations);ck("API public type projection",A.public_types,I.T.types);ck("API contract projection",A.direct_defining_contracts,I.C.contracts);
 for(const[k,pin]of Object.entries(I.pins))ck("whole metadata identity "+k,p(I.raws[k]),pin);
 ck("fresh status",A.status,"SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING");ck("own native calls",A.native_invocations,0);ck("no proof placeholders",/\b(sorry|admit|axiom|native_decide)\b|run_tac|\bunsafe\b/.test(H.maskLean(I.source)),false);

 ck("two measured repair sites",I.inverse.changes.length,2);
 ck("one changed private arithmetic body",I.changed,["growth_charge_input"]);
 ck("unchanged 27 SDK contracts",I.S.contracts.slice(0,27),I.oldSDK.contracts);
 ck("only two new SDK contracts",I.S.contracts.slice(27).map(x=>x.qualified_name),["Nat.div_eq_of_lt_le","Nat.mod_def"]);
 ck("exact source inverse binding",A.source_inverse,p(I.inverseRaw));
 ck("actual old source rejected",I.receipt.status,"REJECTED");
 ck("actual receipt source",I.receipt.source,p(I.oldSource));
 ck("actual receipt stdout digest",I.receipt.stdout.sha256,p(I.stdout).sha256);
 ck("actual old source is not adoptable",I.receipt.adoptable_object,false);
 ck("fresh source has a new identity",p(I.source).git_blob===p(I.oldSource).git_blob,false);
 ck("qualified import identities unchanged",I.L.nodes.filter(n=>n.module!==own).map(n=>[n.module,n.source,n.object]),I.oldClosure.nodes.filter(n=>n.module!==own).map(n=>[n.module,n.source,n.object]));

 return {schema:"P196_NATIVE29_SCALAR_MEASURED_REPAIR_CHECKS_V1",subject:{source:p(I.source),driver:p(I.driver)},status:rows.every(r=>r.pass)?"PASS":"FAIL",comparisons:rows.length,checks:rows,findings:rows.filter(r=>!r.pass),execution:{source:0,driver:0,native:0,grid:0,refs:0}};
};