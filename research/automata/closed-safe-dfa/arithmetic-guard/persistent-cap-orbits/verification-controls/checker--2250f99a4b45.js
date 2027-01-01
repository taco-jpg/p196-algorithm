
const A=JSON.parse(D.API.raw),T=D.types,C=D.contracts,K=D.closure,S=D.source.raw,V=D.driver.raw;
const checks=[];const test=(id,pass,detail)=>checks.push({id,pass:!!pass,...(pass?{}:{detail})});
const eq=(id,a,b)=>test(id,H.equal(a,b),{actual:a,expected:b});
const at=(o,p)=>p.reduce((x,k)=>x?.[k],o);
const imports=s=>[...L.maskLean(s).matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const audit=(s,ns)=>[...L.maskLean(s).matchAll(/^#print\s+axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
const pin=(id,raw,p)=>eq(id,H.textPin(raw),p);
pin("source.pin",S,A.subject.source);pin("driver.pin",V,A.subject.driver);pin("API.pin",D.API.raw,D.API.pin);
eq("API.whole.source",A.whole_source_utf8,S);eq("API.whole.driver",A.complete_public_type_driver.whole_utf8,V);
eq("types.whole.driver",T.complete_driver_utf8,V);eq("subject.module",A.subject.module,"P196.CarrySwitchOriginalPersistentCapOrbit");
eq("API.declarations",A.own_declarations,T.declarations);eq("API.types",A.public_types,T.public_types);eq("API.audits",A.ordered_audits,T.ordered_audits);
eq("source.imports",imports(S),A.direct_imports.map(r=>r.module));
eq("driver.imports",imports(V),[A.subject.module]);
eq("source.namespace",[...L.maskLean(S).matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]),[A.subject.namespace]);
eq("driver.namespace",[...L.maskLean(V).matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]),[A.subject.driver_namespace]);
test("source.no.proof.bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(L.maskLean(S)));
test("driver.no.proof.bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(L.maskLean(V)));
const parsed=L.declarations(S);
eq("three.declarations",parsed.length,3);eq("one.private",parsed.filter(x=>x.visibility==="private").length,1);
eq("two.public",parsed.filter(x=>x.visibility==="public").length,2);
for(let i=0;i<T.declarations.length;i++){const r=T.declarations[i],q=parsed[i],id="decl."+i;
 eq(id+".name",q.name,r.name);eq(id+".kind",q.kind,r.kind);eq(id+".visibility",q.visibility,r.visibility);
 eq(id+".header",q.header,r.full_header);eq(id+".whole",q.full,r.full_declaration);
 eq(id+".source",r.source,A.subject.source);eq(id+".range",[q.start,q.end],[r.source_start_utf16,r.source_end_utf16]);
 pin(id+".header.pin",r.full_header,r.header_identity);pin(id+".whole.pin",r.full_declaration,r.declaration_identity);
 eq(id+".body",r.full_declaration.slice(r.full_declaration.indexOf(":=")+2).trim(),r.body);
}
eq("public.order",A.public_type_order,T.public_types.map(r=>r.qualified_name));
eq("public.selection",T.public_types.map(r=>r.name),parsed.filter(r=>r.visibility==="public").map(r=>r.name));
eq("driver.example.count",[...L.maskLean(V).matchAll(/^example\b/gm)].length,2);
for(let i=0;i<T.public_types.length;i++){const r=T.public_types[i],d=T.declarations[r.source_declaration_index],id="type."+i;
 eq(id+".source",r.source,A.subject.source);eq(id+".driver",r.driver,A.subject.driver);
 eq(id+".full.header",r.complete_source_header,d.full_header);eq(id+".full.type",r.complete_source_type,d.full_header);
 eq(id+".source.span",[r.source_start_utf16,r.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
 eq(id+".example.span",V.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
 pin(id+".example.pin",r.complete_imported_example,r.imported_example_identity);
}
eq("definition.example",T.public_types[0].complete_imported_example,"example (c : Candidate) (k v : Nat) :\n    FiniteRunCap c k v = (∃ hk : k<c.1.1.length, c.2 ⟨k,hk⟩=some v) := rfl");
eq("theorem.full.example.header",T.public_types[1].complete_imported_example.split(":=")[0].trim(),T.public_types[1].complete_source_header.replace(/^theorem actual_persistent_cap_orbit_repeats/,"example"));
eq("source.audit.order",audit(S,A.subject.namespace),A.ordered_audits);
eq("driver.audit.order",audit(V,A.subject.driver_namespace),A.ordered_audits);
eq("one.audit",A.ordered_audits.length,1);
eq("namespace.before",D.correction.whole_before_utf8,D.blobs[D.correction.before.git_blob].raw);
eq("namespace.after",D.correction.whole_after_utf8,S);
pin("namespace.before.pin",D.correction.whole_before_utf8,D.correction.before);
pin("namespace.after.pin",D.correction.whole_after_utf8,D.correction.after);
eq("namespace.regions",D.correction.regions.length,1);
let fw=D.correction.whole_before_utf8,rv=S;
for(const [i,r] of D.correction.regions.entries()){eq("namespace.forward.unique."+i,fw.split(r.old).length-1,1);fw=fw.replace(r.old,r.new);}
for(const [i,r] of [...D.correction.regions].reverse().entries()){eq("namespace.reverse.unique."+i,rv.split(r.new).length-1,1);rv=rv.replace(r.new,r.old);}
eq("namespace.forward.whole",fw,S);eq("namespace.reverse.whole",rv,D.correction.whole_before_utf8);
eq("namespace.all.declarations.literal",L.declarations(rv).map(r=>r.full),parsed.map(r=>r.full));
eq("namespace.imports.literal",imports(rv),imports(S));
eq("addition.files",D.addition.files.length,2);
for(const [i,r] of D.addition.files.entries()){eq("addition.before."+i,r.before,null);eq("addition.raw."+i,r.whole_after_utf8,i===0?S:V);pin("addition.pin."+i,r.whole_after_utf8,r.after);}
eq("contracts.count",C.contracts.length,22);
eq("contracts.owner.count",new Set(C.contracts.map(r=>r.source.git_blob)).size,11);
const byModule=Object.fromEntries(K.modules.map(r=>[r.module,r]));
for(const [i,r] of C.contracts.entries()){const id="contract."+i,x=D.sources[r.source.git_blob],owner=byModule[r.module];
 test(id+".source.available",!!x);if(!x)continue;
 pin(id+".whole.source.pin",x.raw,r.source);
 eq(id+".whole.declaration",x.raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
 test(id+".header.prefix",r.full_declaration.startsWith(r.full_header));
 pin(id+".header.pin",r.full_header,r.header_identity);pin(id+".declaration.pin",r.full_declaration,r.declaration_identity);
 eq(id+".owner.source",owner?.source,r.source);eq(id+".owner.status",r.current_owner_status,owner?.status);
 eq(id+".owner.locator.document",r.current_owner_locator.document,A.complete_source_closure.document);
 const found=at(K,r.current_owner_locator.path);eq(id+".owner.locator.module",found?.module,r.module);eq(id+".owner.locator.source",found?.source,r.source);
 if(r.module==="P196.CarrySwitchOriginalOrbitCluster"){
  const z=D.parentAPI.data.own_declarations.find(q=>q.qualified_name===r.qualified_name);
  test(id+".parent.declaration.exists",!!z);eq(id+".parent.whole.declaration",r.full_declaration,z?.full_declaration);eq(id+".parent.API",r.current_owner_API,D.parentAPI.pin);
 }
}
eq("closure.count",K.modules.length,46);eq("closure.order",K.topological_order,K.modules.map(r=>r.module));
eq("closure.unique",new Set(K.modules.map(r=>r.module)).size,46);
eq("closure.qualified.count",K.modules.filter(r=>r.status==="QUALIFIED_SAVED_PROVIDER").length,44);
eq("closure.pending.parent.count",K.modules.filter(r=>r.status==="SOURCE_ONLY_PARENT_FULL_API_SEALED_NATIVE_PENDING").length,1);
eq("closure.own.count",K.modules.filter(r=>r.status==="OWN_SOURCE_ONLY_NOT_COMPILED").length,1);
eq("closure.object.bytes",K.modules.reduce((n,r)=>n+(r.object?.bytes||0),0),32709648);
const idx=Object.fromEntries(K.modules.map((r,i)=>[r.module,i]));
for(const [i,r] of K.modules.entries()){const id="closure."+i,x=D.sources[r.source.git_blob];
 test(id+".source.available",!!x);if(x){pin(id+".source.pin",x.raw,r.source);eq(id+".imports",imports(x.raw),r.imports);}
 for(const m of r.imports.filter(n=>n.startsWith("P196."))){test(id+".dependency."+m,idx[m]!==undefined&&idx[m]<i);}
 if(r.status==="QUALIFIED_SAVED_PROVIDER"){
  const p=D.actual59.data.providers.find(p=>p.module===r.module&&p.source.git_blob===r.source.git_blob);
  test(id+".actual.provider.exists",!!p);eq(id+".actual.source",r.source,p?.source);eq(id+".actual.object",r.object,p?.object);eq(id+".actual.imports",r.imports,p?.imports);
  eq(id+".scope.unchanged",r.original_qualification_scope_unchanged,true);
  eq(id+".original.scope",r.original_qualification_locator,p?.original_qualification_locator);
  eq(id+".actual.locator.document",r.current_original_provider.document,D.actual59.pin);
  const z=at(D.actual59.data,r.current_original_provider.path);eq(id+".actual.locator.module",z?.module,r.module);eq(id+".actual.locator.source",z?.source,r.source);
  const g=D.graph.data.modules.find(g=>g.module===r.module&&g.source.git_blob===r.source.git_blob);
  test(id+".root.graph.exists",!!g);eq(id+".root.graph.object",g?.object,r.object);
 }else if(r.module===A.subject.module){eq(id+".own.source",r.source,A.subject.source);eq(id+".own.object",r.object,null);}
 else{eq(id+".pending.module",r.module,D.parentAPI.data.subject.module);eq(id+".pending.source",r.source,D.parentAPI.data.subject.source);eq(id+".pending.object",r.object,null);}
}
const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const n of byModule[m].imports.filter(n=>byModule[n]))visit(n);}
visit(A.subject.module);eq("closure.exact.reachable",reached.size,K.modules.length);
eq("API.closure.count",A.counts.complete_modules_including_own,K.modules.length);
eq("API.qualified.count",A.counts.qualified_provider_modules,44);eq("API.pending.count",A.counts.pending_parent_modules,1);
eq("API.object.bytes",A.counts.qualified_provider_object_bytes,32709648);
eq("API.current59",A.current_authority.actual59,D.actual59.pin);
eq("closure.current59",K.current_authority.actual59,D.actual59.pin);
eq("API.current.graph",A.current_authority.current_root77_graph,D.graph.pin);
eq("API.current962",A.current_authority.current962,D.actual59.data.current962);
eq("API.actual36.adoption",A.current_authority.actual36_adoption,D.actual59.data.adoption);
eq("API.no.native.credit",A.current_authority.native_credit,0);
for(const [k,v] of Object.entries(A.execution))eq("execution."+k,v,0);
eq("parent.API.subject.source",D.parentAPI.data.subject.source,A.current_parent_bindings.OrbitCluster.source);
eq("parent.API.subject.driver",D.parentAPI.data.subject.driver,A.current_parent_bindings.OrbitCluster.driver);
eq("parent.API.identity",D.parentAPI.pin,A.current_parent_bindings.OrbitCluster.API);
eq("parent.closed.peer.source",D.parentPeer.data.subject.source,D.parentAPI.data.subject.source);
eq("parent.closed.peer.driver",D.parentPeer.data.subject.driver,D.parentAPI.data.subject.driver);
eq("parent.closed.peer.API",D.parentPeer.data.subject.API,D.parentAPI.pin);
eq("parent.closed.status",D.parentPeer.data.status,"COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
test("parent.historical.pending.retained",A.current_parent_bindings.OrbitCluster.current_API_peer.status==="REQUESTED_AFTER_BOUNDARY");
const semanticFragments=[
["fixed.in.range.cap","∃ hk : k<c.1.1.length, c.2 ⟨k,hk⟩=some v"],
["joint.cutoff","obtain ⟨j,n,hJ,hN,hAt,hU⟩ := hCluster (max J (v+1))"],
["late.index","Nat.le_trans (Nat.le_max_left J (v+1)) hJ"],
["exact.late.cap","obtain ⟨hk,hTag⟩ := hCap j hLate"],
["same.row.pattern","hAt.1.2.1.symm.trans hU.1.2.1"],
["dependent.length","have hLength := congrArg List.length hPattern"],
["same.row.value","have hValue : ((actualRuns q L n).getD k (0,0)).2=v"],
["source.tag","have hFit := hAt.2 ⟨k,hk⟩"],
["cluster.tag","have hFit := hU.2 ⟨k,hkU⟩"],
["none.reserve","change max J (v+1)≤((actualRuns q L n).getD k (0,0)).2 at hFit"],
["reserve.above.v","have hAbove : v+1≤max J (v+1) := Nat.le_max_right J (v+1)"],
["some.value.equality","have ha : a=v := hFit.symm.trans hValue"],
["same.tag.conclusion","exact ⟨hkU,hTagU.trans (congrArg some ha)⟩"],
["eventual.cap.premise","(hCap : ∀ j : Nat, J≤j →\n      FiniteRunCap (iterate profileSuccessor j d) k v)"],
["cap.family.maximality","(hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →\n      FiniteRunCap u k v → rank u≤rank d)"],
["parent.alternative.exact","q L B threshold ha hLow profileSuccessor d hActual hStable"],
["repeat.literal","· exact hRepeat"],
["same.higher.cluster","obtain ⟨u,hu,hRank,hCluster⟩ := hHigher"],
["cap.transfer.higher","(fun j => iterate profileSuccessor j d) u k v J hCap hCluster"],
["maximal.same.u","have hBound := hMaximal u hu hCapU"],
["strict.contradiction","exact False.elim ((Nat.not_lt_of_ge hBound) hRank)"]
];
for(const [id,fragment] of semanticFragments)test("math."+id,S.includes(fragment));
eq("map.source",D.map.current_source,A.subject.source);eq("map.driver",D.map.driver,A.subject.driver);
eq("append.base",D.append.base_map,D.mapPin);
for(const [i,r] of [...D.map.files,...D.append.files].entries()){const x=D.blobs[r.pin.git_blob];test("delivery."+i+".exists",!!x);if(x)pin("delivery."+i+".pin",x.raw,r.pin);}
eq("delivery.unique.paths",new Set([...D.map.files,...D.append.files].map(r=>r.path)).size,17);
return {schema:"P196_PERSISTENT_CAP_ORBIT_RUNTIME_PEER_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
