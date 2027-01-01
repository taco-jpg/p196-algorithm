// Pure static source/API peer predicates; no native, controller, network or source evaluation.
export const checkBodyTypesAndReuse=function(x,hash,canonical){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b),at=(o,p)=>p.reduce((v,k)=>v[k],o);
 const S=x.source,D=x.driver,R=x.reuse,T=x.types,ns="N152CarrySeparation.CarrySwitchOriginalActualFirstContact";
 const extract=(s,name)=>{const all=[...s.matchAll(/^(private )?theorem ([A-Za-z_][A-Za-z_0-9]*)\b/gm)],i=all.findIndex(m=>m[2]===name);if(i<0)throw Error("missing "+name);const start=all[i].index;let end=i+1<all.length?all[i+1].index:s.indexOf("\n#print axioms",start);let z=s.slice(start,end).trimEnd();const p=z.indexOf("\n/--");if(p>=0)z=z.slice(0,p).trimEnd();return{start,end:start+z.length,full:z,header:z.slice(0,z.indexOf(" := by")),body:z.slice(z.indexOf(" := by")+6)};};
 add("source-pin",eq(hash(S),x.sourcePin));add("driver-pin",eq(hash(D),x.driverPin));
 for(const f of x.inverse.files){const current=f.name==="source"?S:D;add(f.name+":whole-addition-text",f.before_utf8===""&&f.after_utf8===current);add(f.name+":whole-addition-hash",eq(hash(f.before_utf8),f.before)&&eq(hash(current),f.after));let q=f.before_utf8;for(const r of f.regions){add(f.name+":addition-region",q.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);q=q.slice(0,r.start_utf16)+r.after+q.slice(r.start_utf16+r.before.length);}add(f.name+":forward-whole",q===current);for(const r of [...f.regions].reverse())q=q.slice(0,r.start_utf16)+r.before+q.slice(r.start_utf16+r.after.length);add(f.name+":reverse-empty",q==="");}
 add("type-owner",eq(T.source,x.sourcePin)&&eq(T.driver,x.driverPin)&&T.count===3&&T.public_types.length===3);
 const pub=["actual_supplied_strict_prefix_stock_phases","actual_first_contact_negative_timer","actual_first_reserve_loss_negative_contact"],examples=[...D.matchAll(/^example\b/gm)].map((m,i,a)=>D.slice(m.index,i+1<a.length?a[i+1].index:D.indexOf("\n#print axioms",m.index)).trimEnd());
 add("three-driver-examples",examples.length===3);
 for(let i=0;i<3;i++){
  const t=T.public_types[i],d=extract(S,pub[i]),e=examples[i],sep=e.indexOf(" :=\n");
  add(pub[i]+":literal-header",t.name===pub[i]&&t.full_header===d.header&&eq(t.source,x.sourcePin)&&eq(t.driver,x.driverPin));
  add(pub[i]+":source-declaration-extent",S.slice(t.source_start_utf16,t.source_end_utf16)===d.full);
  add(pub[i]+":header-extent-identity",S.slice(t.source_header_start_utf16,t.source_header_end_utf16)===d.header&&eq(hash(d.header),t.header_identity));
  add(pub[i]+":full-imported-example-extent",e===t.full_imported_example&&D.slice(t.driver_start_utf16,t.driver_end_utf16)===e&&eq(hash(e),t.example_identity));
  add(pub[i]+":complete-header-example",e.slice(0,sep)===d.header.replace("theorem "+pub[i],"example"));
  add(pub[i]+":explicit-argument-order",e.slice(sep+4).trim()==="@"+ns+"."+pub[i]+" "+t.explicit_arguments.join(" "));
  add(pub[i]+":same-n-no-hLow-or-GreatestActual",!d.header.includes("hLow")&&!d.header.includes("GreatestActual")&&d.header.includes("actualStock q L c n"));
 }
 add("audit-order",eq(T.ordered_audits,pub.map(n=>ns+"."+n))&&eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),pub)&&eq([...D.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),T.ordered_audits));
 add("credited-private-count",R.private_literal_adapters.length===5);
 for(const a of R.private_literal_adapters){const cur=extract(S,a.name),don=extract(x.donorSource,a.name);add(a.name+":complete-private-body",cur.full===don.full&&cur.full===a.full_declaration);add(a.name+":private-declaration-identity",eq(hash(cur.full),a.declaration_identity));}
 for(const a of R.public_transformations){let s=a.before_utf8;const cur=extract(S,a.new_name),don=extract(x.donorSource,a.old_name);add(a.new_name+":old-exact-donor",s===don.full);for(let i=0;i<a.edits.length;i++){const e=a.edits[i];add(a.new_name+":edit"+i,s.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before);s=s.slice(0,e.start_utf16)+e.after+s.slice(e.start_utf16+e.before.length);}add(a.new_name+":whole-transformed-body",s===a.after_utf8&&s===cur.full);for(const e of [...a.edits].reverse())s=s.slice(0,e.start_utf16)+e.before+s.slice(e.start_utf16+e.after.length);add(a.new_name+":whole-reverse",s===don.full);}
 const B=R.strict_prefix_body,donor=x.actualTailSource.slice(B.donor_span[0],B.donor_span[1]);
 add("strict-prefix-donor-complete",donor===B.donor_full_declaration);add("strict-prefix-old-body-bound",donor.slice(donor.indexOf(" := by")+7)===B.old_body_utf8);add("strict-prefix-new-body-bound",extract(S,pub[0]).body.slice(1)===B.new_body_utf8);
 add("strict-prefix-one-input-premise-edit",B.edits.length===1&&B.edits[0].before==="(hWindow r (by omega))"&&B.edits[0].after==="(hBefore r hr)"&&B.old_body_utf8.replace(B.edits[0].before,B.edits[0].after)===B.new_body_utf8);
 add("strict-prefix-final-step-local-reserve",extract(S,pub[0]).full.includes("(hBefore r hr)")&&!extract(S,pub[0]).full.includes("hBefore t"));
 add("strict-prefix-rank-premise-proved",extract(S,pub[0]).full.includes("periodic_phase_rank c (p*(j+1)) j hReturn' hBound")&&extract(S,pub[0]).full.includes("(hStable (r+1)).trans (hStable r).symm"));
 add("parent-first-loss-current-source",eq(x.parentAPI.subject.source,x.parentSourcePin)&&eq(x.parentPeer.subject.source,x.parentSourcePin));
 add("parent-first-loss-peer-closed",x.parentPeer.status==="CLOSED_UNCHANGED_COMPLETE_SOURCE_TYPES_AND_CURRENT_DEPENDENCIES_NATIVE_PENDING");
 const h=x.parentAPI.own_declarations.find(z=>z.name==="actual_first_reserve_loss").full_header;
 add("parent-horizon-j-strict",h.includes("j<reserveLossHorizon")&&h.includes("r≤j")&&h.includes("(n+(j+1))"));
 add("current-horizon-terminal-inclusive",extract(S,pub[2]).header.includes("p<t ∧ t≤reserveLossHorizon")&&extract(S,pub[2]).full.includes("⟨j+1,hpBefore,by omega,hBefore"));
 add("contact-coordinate-independent-horizon-index",extract(S,pub[2]).header.includes("(n i0 : Nat)")&&extract(S,pub[2]).header.includes("∃ i : Nat")&&!extract(S,pub[2]).header.includes("i=i0"));
 return{schema:"P196_FRONTIER_ACTUAL_FIRST_CONTACT_BODY_TYPE_REUSE_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkAPIContractsAndClosure=function(x,hash,canonical){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>canonical(a)===canonical(b),P=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pe=(a,b)=>!!a&&!!b&&eq(P(a),P(b)),drop=(o,k)=>Object.fromEntries(Object.entries(o).filter(([n])=>n!==k));
 const A=x.API,S=x.source,D=x.driver,C=x.closure,T=x.types,K=x.contracts,own=x.declarationDocument.declarations;
 add("subject-exact-source-driver",pe(A.subject.source,x.sourcePin)&&pe(A.subject.driver,x.driverPin)&&A.whole_source_utf8===S);
 add("complete-driver-text",A.complete_public_type_driver.whole_utf8===D||A.complete_public_type_driver.full_utf8===D||A.complete_public_type_driver.utf8===D||A.complete_public_type_driver.text===D);
 add("counts-eight-five-three-three",A.counts.complete_declarations===8&&A.counts.private_declarations===5&&A.counts.public_types===3&&A.counts.ordered_audits===3);
 add("counts-contracts-suppliers-cone",A.counts.direct_defining_contracts===41&&A.counts.whole_project_suppliers===22&&A.counts.modules===73&&A.counts.qualified_providers===54&&A.counts.pending_parent_sources===18&&A.counts.own_uncompiled===1);
 add("own-declaration-document-literal",eq(A.own_declarations,own)&&x.declarationDocument.count===8&&pe(x.declarationDocument.source,x.sourcePin));
 add("complete-types-document-literal",eq(A.public_types,T.public_types)&&eq(A.ordered_audits,T.ordered_audits)&&eq(A.public_type_order,T.public_types.map(z=>z.qualified_name)));
 add("contracts-document-literal",eq(A.direct_defining_contracts.contracts,K.contracts)&&K.count===41&&A.direct_defining_contracts.count===41);
 add("closure-document-literal",eq(drop(A.complete_source_closure,"reference"),C));
 const pub=own.filter(z=>z.visibility==="public");
 for(const d of own){
  const n=d.name;
  add(n+":source-owner",pe(d.source,x.sourcePin)&&d.namespace===A.subject.namespace&&d.module===A.subject.module);
  add(n+":complete-declaration-extent",S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration&&pe(hash(d.full_declaration),d.declaration_identity));
  add(n+":complete-header-extent",S.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header&&pe(hash(d.full_header),d.header_identity));
  const binderResult=d.full_header.slice(d.full_header.indexOf(n)+n.length).trim();
  add(n+":full-binders-result",binderResult===d.binders+" :\n  "+d.return_type||binderResult===d.binders+" :\n    "+d.return_type||binderResult===d.binders+" :\n"+d.return_type||binderResult===d.binders+" : "+d.return_type);
  add(n+":full-type-canonical",d.full_type==="∀ "+d.binders+",\n  "+d.return_type);
 }
 for(let i=0;i<3;i++){
  const t=A.public_types[i],d=pub[i];add(t.name+":API-public-header-type",t.name===d.name&&t.full_header===d.full_header&&t.full_type===d.full_type&&eq(t.api_declaration_locator,["own_declarations",A.own_declarations.findIndex(z=>z.name===d.name)]));
 }
 const srcMap=new Map(x.suppliers.map(v=>[v.module,v]));
 add("supplier22-distinct",srcMap.size===22&&x.suppliers.length===22);
 for(const r of x.suppliers){add(r.module+":whole-owner-hash",pe(hash(r.raw),r.source));}
 for(const r of K.contracts){
  const p=srcMap.get(r.module),n=r.qualified_name;
  add(n+":whole-owner-current",!!p&&pe(p.source,r.source));
  add(n+":literal-owner-extent",!!p&&p.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  add(n+":header-and-declaration-identity",r.full_declaration.startsWith(r.full_header)&&pe(hash(r.full_header),r.header_identity)&&pe(hash(r.full_declaration),r.declaration_identity));
 }
 const sd=A.standard_library_dependencies;
 add("official-Int4.19-contract",sd.version==="leanprover/lean4:v4.19.0"&&sd.declaration==="Int.mul_le_mul_of_nonneg_left"&&pe(hash(x.standardSource),sd.source)&&x.standardSource.slice(sd.source_start_utf16,sd.source_end_utf16)===sd.full_declaration);
 add("standard-contract-reference",eq(drop(sd,"reference"),x.standardDocument));
 const rm=new Map(C.modules.map(r=>[r.module,r])),pm=new Map(x.parentClosure.modules.map(r=>[r.module,r])),qm=new Map(x.qualified54.providers.map(r=>[r.module,r]));
 add("closure73-unique",rm.size===73&&C.modules.length===73&&C.topological_order.length===73&&new Set(C.topological_order).size===73);
 add("closure54-plus18-plus-own",eq(C.counts,{modules:73,qualified_providers:54,pending_parent_sources:18,own_uncompiled:1,prior_object_bytes:37465576}));
 const pidx=new Map(C.topological_order.map((v,i)=>[v,i]));const edges=[];let byteCount=0,objects=0;
 for(const r of C.modules){
  if(r.module!==A.subject.module){const p=pm.get(r.module);add(r.module+":parent-identity-imports",p&&pe(p.source,r.source)&&eq(p.object,r.object)&&eq(p.imports,r.imports));}
  add(r.module+":topological-imports",r.imports.every(dep=>!dep.startsWith("P196.")||(rm.has(dep)&&pidx.get(dep)<pidx.get(r.module))));
  for(const dep of r.imports)edges.push({from:r.module,to:dep});
  if(r.object){const q=qm.get(r.module);add(r.module+":qualified-original-identity-scope",q&&pe(q.source,r.source)&&pe(q.object,r.object)&&eq(q.imports,r.imports));byteCount+=r.object.bytes;objects++;}
 }
 add("complete-edge-array",eq(edges,C.edges));
 add("qualified54-total",objects===54&&byteCount===37465576);
 const self=rm.get(A.subject.module);
 add("own-uncompiled-sole-direct-import",self.object===null&&pe(self.source,x.sourcePin)&&eq(self.imports,["P196.CarrySwitchOriginalActualFirstReserveLoss"])&&self.status==="OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_FIXED_GUARD34");
 const reachable=new Set(),visit=mod=>{if(reachable.has(mod))return;reachable.add(mod);for(const dep of rm.get(mod).imports)if(dep.startsWith("P196."))visit(dep);};visit(A.subject.module);add("exact-entire-import-cone",reachable.size===73);
 add("current-original33-boundary",pe(A.current_authority.adoption33,x.adoptionPin)&&pe(A.current_authority.current955,x.contextPin)&&A.current_authority.source_type_admissions_original33===0&&x.adoption.source_and_type_admissions.length===0);
 add("source-fresh955",!x.context.excluded_source_ids.includes(x.sourcePin.git_blob)&&x.context.count===955);
 add("outside-fixed19",A.selection_scope.includes("Outside fixed19 Guard34")&&!x.manifest.build_order.some(t=>pe(t.source,x.sourcePin)));
 return{schema:"P196_FRONTIER_ACTUAL_FIRST_CONTACT_API_CLOSURE_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};

export const checkFinalDelivery=function(x,hash,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),P=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pe=(a,b)=>!!a&&!!b&&eq(P(a),P(b)),add=(name,pass)=>rows.push({name,pass:!!pass});
 const A=x.API,I=x.INDEX,H=x.HANDOFF,M=x.MAP,R=x.READBACK,files=[...M.files,...x.APPEND.files],paths=new Set(files.map(z=>z.path));
 add("delivery17-plus4",M.files.length===17&&x.APPEND.files.length===4&&paths.size===21);
 for(const z of files){add("readback:"+z.path,pe(hash(x.texts[z.git_blob]),z));}
 add("research-text-only-map",files.every(z=>z.path.startsWith(M.root+"/")&&!z.path.endsWith("/ACTIVATE.json")&&!z.path.startsWith("lean/")));
 add("index-current-subject",pe(I.subject.source,A.subject.source)&&pe(I.subject.driver,A.subject.driver)&&pe(I.subject.API,x.APIPin));
 add("index-complete-documents",pe(I.source_public_types,x.typesPin)&&pe(I.declarations,x.declarationsPin)&&pe(I.contracts,x.contractsPin)&&pe(I.closure,x.closurePin)&&pe(I.whole_addition,x.inversePin)&&pe(I.exact_donor_reuse,x.reusePin));
 add("handoff-current-subject",eq(I.subject,H.subject)&&pe(H.index,x.INDEXPin)&&pe(H.map,x.MAPPin)&&pe(I.map,x.MAPPin));
 add("index-counts-exact-API",eq(I.counts,A.counts)&&eq(H.counts,A.counts));
 add("author-static697-zero",I.static.comparisons===697&&I.static.findings===0);
 add("readback17-exact",R.count===17&&R.files.length===17&&R.findings.length===0&&R.source_executed===false&&R.driver_executed===false);
 for(const b of A.current_parent_bindings){
  const p=x.peers[b.distinct_peer.git_blob],a=x.parentAPIs[b.API.git_blob];
  add(b.module+":exact-closed-parent-source-API",p&&a&&pe(p.subject.source,b.source)&&pe(p.subject.API||p.subject.api,b.API)&&pe(a.subject.source,b.source)&&p.status.startsWith("CLOSED"));
  add(b.module+":driver-if-declared",!b.driver||(pe(b.driver,p.subject.driver)&&pe(b.driver,a.subject.driver)));
 }
 const pm=new Map(x.parentClosure.modules.map(z=>[z.module,z]));
 add("71-inherited-complete-scope-rows-literal",x.closure.modules.filter(z=>pm.has(z.module)&&z.module!==x.parentModule).every(z=>eq(z,pm.get(z.module))));
 add("historical-donor-transitive-pending-retained",x.closure.modules.some(z=>z.module==="P196.CarrySwitchOriginalFirstContact"&&z.source.git_blob==="54f9ba1b5bdf74bdabae4b22eb14bb32fefccdd1"&&z.object===null&&z.status==="EXPLICIT_UNINVOKED_IN_ORIGINAL33"));
 add("new-module-only-direct-parent-import",eq(x.closure.modules.find(z=>z.module===A.subject.module).imports,[x.parentModule]));
 add("no-author-source-native-credit",A.execution.source===0&&A.execution.driver===0&&A.execution.provider===0&&A.execution.compiler===0&&A.execution.native===0&&A.execution.original_endpoint===0&&A.execution.archive===0&&A.execution.refs===0);
 return {schema:"P196_FRONTIER_ACTUAL_FIRST_CONTACT_FINAL_DELIVERY_JOIN_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows};
};
