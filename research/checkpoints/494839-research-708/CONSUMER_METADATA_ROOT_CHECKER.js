
function validateConsumerNative20(I,H,P){
 const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 const A=I.api,O=I.oldAPI,C=I.closure,OldC=I.oldClosure,cs=I.contracts,pr=I.providers.providers;
 const own=A.subject.module,all="P196.OriginalMotifEscapeAllFrames",scalar="P196.OriginalMotifZeroScalarEscape";
 const imp=s=>Array.from(P.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 const audits=s=>Array.from(P.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 eq("own.subject.literal",A.subject,O.subject);
 eq("own.fullSource.literal",A.whole_source_utf8,O.whole_source_utf8);
 eq("own.completeDriver.literal",A.complete_public_type_driver,O.complete_public_type_driver);
 for(const key of ["own_declarations","declaration_document","public_types","public_type_order","ordered_audits","source_ordered_audits","public_type_document","standard_library_reuse","whole_addition_inverse","mathematical_contract","source_packet"])eq("own."+key+".literal",A[key],O[key]);
 eq("own.source.hash",H.textPin(A.whole_source_utf8),A.subject.source);
 const driver=typeof A.complete_public_type_driver==="string"?A.complete_public_type_driver:A.complete_public_type_driver.whole_utf8;
 eq("own.driver.hash",H.textPin(driver),A.subject.driver);
 eq("own.driver.audits",audits(driver),A.ordered_audits);
 eq("own.source.audits",audits(A.whole_source_utf8),A.ordered_audits);
 ok("own.context.unconsumed",!I.context.excluded_source_ids.includes(A.subject.source.git_blob));
 eq("prior.sourcePeer.source",I.oldPeer.subject.source,A.subject.source);
 eq("prior.sourcePeer.driver",I.oldPeer.subject.driver,A.subject.driver);
 eq("prior.sourcePeer.API",I.oldPeer.subject.API??I.oldPeer.subject.api,I.oldAPIPin);
 eq("historical.API",A.historical_API,I.oldAPIPin);
 eq("historical.peer",A.historical_whole_peer,I.oldPeerPin);
 eq("current.authority",A.current_authority,I.authority);
 eq("closure.authority",C.current_authority,I.authority);
 eq("providers.first155",pr.slice(0,155),I.oldProviders.providers);
 eq("providers.count",pr.length,156);
 eq("context.declaredUnion",I.context.excluded_source_ids,[...I.oldContext.excluded_source_ids,...I.context.entered_native20.map(x=>x.source.git_blob)].sort());
 eq("context.count",I.context.excluded_source_ids.length,1071);
 const by=new Map(C.nodes.map(n=>[n.module,n]));
 eq("closure.modules.literal",C.topological_order,OldC.topological_order);
 eq("closure.edges.literal",C.edges,OldC.edges);
 eq("closure.standardEdges.literal",C.standard_edges,OldC.standard_edges);
 let qualified=0,pending=0;
 for(let j=0;j<C.nodes.length;j++){
   const n=C.nodes[j],o=OldC.nodes[j];
   eq("node."+j+".module",n.module,o.module);
   eq("node."+j+".hash",H.textPin(n.full_source_utf8),n.source);
   eq("node."+j+".imports",imp(n.full_source_utf8),n.imports);
   eq("node."+j+".importListLiteral",n.imports,o.imports);
   if(n.module!==all||own!=="P196.OriginalMotifZeroEntryObstruction"){
     eq("node."+j+".wholeSourceLiteral",n.full_source_utf8,o.full_source_utf8);
     eq("node."+j+".sourceLiteral",n.source,o.source);
   }else{
     eq("node."+j+".freshAllFrames",n.source,I.allFramesAPI.subject.source);
     eq("node."+j+".freshAllFramesWhole",n.full_source_utf8,I.allFramesAPI.subject.full_source_utf8);
   }
   if(n.module===own){eq("node.own.object",n.object,null);continue;}
   const i=pr.findIndex(r=>r.module===n.module&&H.equal(r.source,n.source));
   if(i>=0){
     qualified++;
     eq("node."+j+".qualifiedStatus",n.status,"EXACT_ADOPTED156_PROVIDER");
     eq("node."+j+".object",n.object,pr[i].object);
     eq("node."+j+".authority",n.qualification.authority,I.authority.providers);
     eq("node."+j+".path",n.qualification.path,["providers",i]);
     eq("node."+j+".completeOriginalScope",n.qualification.complete_original_scope,pr[i]);
   }else{
     pending++;
     eq("node."+j+".pendingObject",n.object,null);
     const peer=n.module===all?I.allFramesPeer:I.tracePeer;
     eq("node."+j+".pendingSource",n.source,peer.subject.source);
     eq("node."+j+".pendingDriver",n.qualification.driver,peer.subject.driver);
     eq("node."+j+".pendingAPI",n.qualification.API,peer.subject.API);
     eq("node."+j+".pendingPeerStatus",n.qualification.peer_status,peer.status);
     ok("node."+j+".pendingFresh",!I.context.excluded_source_ids.includes(n.source.git_blob));
   }
 }
 eq("counts.qualified",qualified,own==="P196.OriginalMotifActualEntryObstruction"?34:22);
 eq("counts.pending",pending,1);
 eq("counts.APIqualified",A.counts.qualified_providers,qualified);
 eq("counts.APIpending",A.counts.pending_parents,pending);
 eq("counts.closureQualified",C.counts.qualified_imported,qualified);
 eq("counts.closurePending",C.counts.pending_imported,pending);
 eq("contracts.countLiteral",cs.contracts.length,I.oldContracts.contracts.length);
 for(let j=0;j<cs.contracts.length;j++){
   const r=cs.contracts[j],old=I.oldContracts.contracts[j],n=by.get(r.module);
   for(const key of ["name","qualified_name","kind","private","full_header","full_declaration","header_identity","declaration_identity"])eq("contract."+j+"."+key+".literal",r[key],old[key]);
   eq("contract."+j+".source",r.source,n.source);
   eq("contract."+j+".slice",n.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
   eq("contract."+j+".startByte",r.source_start_byte,H.textPin(n.full_source_utf8.slice(0,r.source_start_utf16)).bytes);
   eq("contract."+j+".endByte",r.source_end_byte,H.textPin(n.full_source_utf8.slice(0,r.source_end_utf16)).bytes);
   eq("contract."+j+".qualification",r.current_qualification,n.qualification);
 }
 for(const w of cs.whole_suppliers){
   const n=by.get(w.module);
   eq("whole."+w.module+".source",w.source,n.source);
   eq("whole."+w.module+".text",w.full_source_utf8,n.full_source_utf8);
 }
 eq("API.contracts",A.direct_defining_contracts,cs.contracts);
 eq("API.contractPin",A.contract_document,I.pins.contracts);
 eq("API.closurePin",A.complete_source_closure,I.pins.closure);
 eq("API.parentPin",A.current_parent_qualification,I.pins.parents);
 eq("API.reusePin",A.reuse,I.pins.reuse);
 eq("parents.authority",I.parents.current_authority,I.authority);
 const b=A.current_parent_bindings.find(x=>x.module===scalar),s=pr[155];
 for(const [k,v]of [["source",s.source],["driver",s.driver],["API",s.source_API],["peer",s.source_peer],["object",s.object]])eq("admittedScalar."+k,b[k],v);
 eq("admittedScalar.status",b.status,"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
 eq("admittedScalar.path",b.current_qualification.path,["providers",155]);
 eq("admittedScalar.scope",b.current_qualification.complete_original_scope,s);
 const ps=A.current_parent_bindings.filter(x=>x.module!==scalar);
 eq("pending.bindingCount",ps.length,1);
 const pb=ps[0],n=by.get(pb.module),peer=pb.module===all?I.allFramesPeer:I.tracePeer;
 eq("pending.bindingSource",pb.source,n.source);
 eq("pending.bindingPeerAPI",pb.API,peer.subject.API);
 eq("pending.bindingPeerSource",pb.source,peer.subject.source);
 eq("pending.bindingPeerDriver",pb.driver,peer.subject.driver);
 eq("pending.bindingStatus",pb.peer_status,peer.status);
 if(own==="P196.OriginalMotifZeroEntryObstruction"){
   const u=I.adoption.uninvoked.find(r=>r.source.git_blob===A.subject.source.git_blob);
   ok("own.native20ExplicitUninvoked",!!u&&u.status==="EXPLICIT_UNINVOKED"&&u.consumed===false);
   eq("pending.AllFrames.sourceInverse",pb.source_inverse,I.allFramesAPI.measured_native20_repair.source_inverse);
   eq("pending.AllFrames.stdout",pb.measured_stdout,I.allFramesAPI.measured_native20_repair.stdout);
   eq("pending.AllFrames.failedSource",pb.rejected_source,I.allFramesAPI.measured_native20_repair.failed_source);
   ok("pending.AllFrames.failedConsumed",I.context.excluded_source_ids.includes(pb.rejected_source.git_blob));
   for(const r of I.reuse.public_reuse){
     const n=by.get(r.module),old=I.oldReuse.public_reuse.find(x=>x.qualified_name===r.qualified_name);
     eq("reuse."+r.qualified_name+".headerLiteral",r.full_header,old.full_header);
     eq("reuse."+r.qualified_name+".bodyIdentityLiteral",r.declaration_identity,old.declaration_identity);
     eq("reuse."+r.qualified_name+".owner",r.source,n.source);
     eq("reuse."+r.qualified_name+".qualification",r.current_qualification,n.qualification);
   }
 }else{
   eq("reuse.entireDocumentLiteral",I.reuse,I.oldReuse);
   eq("parents.pendingTraceOnly",Object.keys(I.parents.pending_imports),["P196.OriginalMotifEscapeTrace"]);
   eq("parents.admittedCount",I.parents.admitted_imports.length,34);
 }
 eq("native20.newOwnAdmission",A.native20_supplier_update.own_admitted,false);
 eq("native20.newOwnConsumption",A.native20_supplier_update.own_consumed,false);
 return{schema:"P196_NATIVE20_CONSUMER_METADATA_REBIND_CHECKS_V1",subject:A.subject,comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,scope:"Source/driver/full public statements and all defining public bodies are unchanged. Checks cover exact current authority, supplier ownership, declaration extents and complete parent qualification only.",execution:{source:0,driver:0,native:0,original_endpoints:0,provider_replays:0,refs:0}};
}
function reviewConsumer156Root(I,H,P,W){
 const base=validateConsumerNative20(I,H,P),checks=base.rows.map(x=>({label:x.name,matched:x.pass})),eq=(label,a,b)=>checks.push({label:"ROOT "+label,matched:H.equal(a,b)});
 for(const[k,w]of Object.entries(W.documents))eq("whole immutable "+k,H.textPin(w.raw),w.pin);
 const A=I.api,O=I.oldAPI,changed=[...new Set([...Object.keys(O),...Object.keys(A)])].filter(k=>!H.equal(O[k],A[k]));
 const allowed=new Set(["status","complete_source_closure","current_authority","authority_scope","current_parent_bindings","current_parent_qualification","contract_document","direct_defining_contracts","whole_supplier_sources","counts","source_packet_scope","reuse","native19_parent_repair","historical_API","historical_whole_peer","historical_static_checks","historical_parent_qualification","native20_supplier_update","static_checks","authorship"]);
 eq("all other API fields literal",changed.filter(k=>!allowed.has(k)),[]);
 if(!H.equal(A.authorship,O.authorship)){
 const oa={...O.authorship},na={...A.authorship};delete oa.independent_peer;delete na.independent_peer;
 eq("literal source attribution",na,oa);
 eq("sole authorship update names prior Root closure",A.authorship.independent_peer,"Root closed the original complete source/type/API packet at13ae47. This derivative changes authority metadata only; the current narrow metadata join is pending Root.");
 }
 const draft=JSON.parse(JSON.stringify(A));delete draft.static_checks;
 eq("final API differs from checked draft only by checks pointer",H.textPin(JSON.stringify(draft,null,2)+"\n"),W.locators.API_draft);
 eq("prior Root whole source review closed",I.oldPeer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
 eq("prior Root whole source findings",I.oldPeer.findings,[]);
 eq("exact final API source",A.subject.source,I.oldPeer.subject.source);eq("exact final API driver",A.subject.driver,I.oldPeer.subject.driver);
 eq("actual156 authority",I.authority.providers,W.authority.providers);
 eq("actual1071 authority",I.authority.context,W.authority.context);
 eq("actual20 adoption",I.authority.adoption,W.authority.adoption);
 eq("actual20 ratification",I.authority.ratification,W.authority.ratification);
 eq("actual20 ratification providers",W.ratification.providers,W.authority.providers);
 eq("actual20 ratification adoption",W.ratification.adoption,W.authority.adoption);
 eq("actual20 source disposition",[I.adoption.source_and_type_admissions.length,I.adoption.rejected_sources.length,I.adoption.uninvoked.length],[1,1,1]);
 eq("only Scalar newly qualified",I.providers.providers[155].source.git_blob,"6ce5a9e58079675f8c4295de0aa7123c8ea02588");
 eq("Scalar actual source/full types",[I.providers.providers[155].public_types,I.providers.providers[155].ordered_type_audits.length],[5,5]);
 for(const n of I.closure.nodes){if(n.module===A.subject.module||n.object!==null)continue;const peer=n.module==="P196.OriginalMotifEscapeAllFrames"?I.allFramesPeer:I.tracePeer,pin=n.module==="P196.OriginalMotifEscapeAllFrames"?W.allFramesPeerPin:W.tracePeerPin;
 eq("exact pending peer identity "+n.module,n.qualification.peer,pin);eq("closed pending peer findings "+n.module,peer.findings,[]);}
 return {schema:"P196_NATIVE20_CONSUMER156_ROOT_METADATA_REVIEW_V1",subject:A.subject,comparisons:checks.length,checks,findings:checks.filter(x=>!x.matched),changed_API_fields:changed,retained_whole_source_peer:I.oldPeerPin,actual_source_invocations:0,actual_driver_invocations:0};
}
