function checkNative37AdopterPacket(d,H){
 const checks=[],record=(pass,label)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);},exact=(a,b,label)=>record(H.equal(a,b),label);
 const parse=w=>JSON.parse(w.raw);
 for(const [name,w] of Object.entries(d)){record(w&&typeof w.raw==="string"&&w.pin,"whole static wrapper "+name);exact(H.textPin(w.raw),w.pin,"whole immutable input "+name);}
 const source=d.source.raw,old=d.base_source.raw,B=parse(d.bindings),I=parse(d.source_inverse),M=parse(d.input_map);
 exact([I.before.pin,I.before.raw],[d.base_source.pin,old],"whole inverse original bytes");
 exact([I.after.pin,I.after.raw],[d.source.pin,source],"whole inverse successor bytes");
 exact(M.source,d.source.pin,"input map source");exact(M.bindings,d.bindings.pin,"input map bindings");
 const currentAt=source.indexOf("function buildFinite196Native37Adoption(input){");
 const oldAt=old.indexOf("function buildFinite196Native34Adoption(input){");
 record(currentAt>0&&oldAt>0,"exact current and retained function declarations");
 exact(source.slice(0,oldAt),old.slice(0,oldAt),"all old hash helpers and historical bindings literal");
 const oldBody=old.slice(oldAt),oldLines=oldBody.split("\n");
 const retained=oldLines.slice(0,339).join("\n").replace("function buildFinite196Native34Adoption(input)","function verifyRetainedNative34History(input)")+"\n  return true;\n}\n";
 const retainedAt=source.indexOf("function verifyRetainedNative34History(input){");
 exact(source.slice(retainedAt,retainedAt+retained.length),retained,"all prior historical validation predicates literal, no adoption construction");
 exact(H.textPin(retained),I.retained_historical_validation.body,"retained history extraction identity");
 const savedB=Function(source+";return NATIVE37_ADOPTION_BINDINGS;")();
 exact(savedB,B,"embedded bindings exact external whole record");
 const rawD={};
 for(const [key,pin] of Object.entries(M.documents)){record(d[key],"input document "+key);exact(d[key].pin,pin,"input map identity "+key);rawD[key]={pin:d[key].pin,raw:d[key].raw};}
 exact(Object.keys(rawD).length,33,"complete33 actual input documents");
 const plan=parse(d.plan),obs=parse(d.observation),prior=parse(d.prior_providers),ledger=parse(d.prior_consumption),inv=parse(d.observer_input).documents.inventory;
 exact([B.prior_providers,B.prior_consumption,B.prior_adoption],[d.prior_providers.pin,d.prior_consumption.pin,d.prior_adoption.pin],"actual195 authority bindings");
 exact([B.plan,B.observer,B.observer_peer],[d.plan.pin,d.observer_source.pin,d.observer_peer.pin],"current exact reviewed observer tuple");
 exact([B.expected_counts,plan.counts],[plan.counts,{copied_providers:195,copied_object_bytes:105690600,new_sources:9,source_bytes:173535,drivers:9,driver_bytes:17402,public_types:28,ordered_audits:28}],"fixed nine whole source/type counts");
 const memberStart="  const members=new Map(),seenReadback=new Set();",outputStart="  const totalProviders=";
 const oldCandidate=oldBody.slice(oldBody.indexOf(memberStart),oldBody.indexOf(outputStart)).replaceAll("192","195");
 const currentCandidate=source.slice(source.indexOf(memberStart,currentAt),source.indexOf(outputStart,currentAt));
 exact(currentCandidate,oldCandidate,"all source/type/object/axiom/partial gates literal except exact baseline copy count");
 record(source.includes('exact(providers.slice(0,195),prior.providers,"first195 complete rows remain literal");'),"whole first195 prefix equality enforced");
 record(source.includes("const currentDoc=wrap(current),providers=[...prior.providers,...admissions];"),"literal append-only provider construction");
 record(source.includes("binary_full_readback:{prior195:copy(prior.binary_full_readback),native37:D.member_readback.pin}"),"exact outer prior195/native37 custody");
 record(source.includes('exact(ids.length,1130+consumed.length,"only actually consumed fresh identities added");'),"consumption union has only actual entered sources");
 record(d.observer_source.raw.includes('"/native311-runtime-"')&&!d.observer_source.raw.includes('"/native371-runtime-"'),"literal numeric native311 runtime retained");
 const admissionBoundary=source.indexOf("  const admissions=[];",currentAt);
 record(admissionBoundary>currentAt,"pure metadata boundary precedes admission construction");
 let metadata=source.slice(0,currentAt)+source.slice(currentAt,admissionBoundary).replace("function buildFinite196Native37Adoption(input)","function checkNative37AdoptionMetadata(input)")+"\nreturn {selected:targets.length,candidate_indices:candidates.map(c=>c.index),consumed:consumed.length,rejected:rejected.length,uninvoked:uninvoked.length};\n}";
 const requirePrefix="const require=(ok,label)=>{if(!ok)throw Error(";
 record(metadata.split(requirePrefix).length-1===2,"two exact historical/current require adapters");
 metadata=metadata.replaceAll(requirePrefix,"const require=(ok,label)=>{onCheck(ok,label);if(!ok)throw Error(");
 const evaluate=Function("onCheck",metadata+";return checkNative37AdoptionMetadata;");
 const metadataSummary=evaluate((ok,label)=>record(ok,"metadata: "+label))({schema:M.input_schema,documents:rawD});
 exact(metadataSummary,{selected:9,candidate_indices:[2,7,8],consumed:7,rejected:4,uninvoked:2},"exact actual complete mixed partition without invoking adopter");
 const inventory=parse(inv),members=new Map(inventory.files.map(r=>[r.path,r.pin]));
 const consumed=obs.source_dispositions.filter(r=>r.consumed),uninvoked=obs.source_dispositions.filter(r=>r.status==="EXPLICIT_UNINVOKED"),rejects=obs.source_dispositions.filter(r=>r.status==="SOURCE_REJECTED");
 exact([obs.status,obs.comparisons,obs.findings,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",1018,[],3,13,13],"actual observation status/counts");
 exact(obs.source_dispositions.map(r=>[r.index,r.status,r.consumed]),[[0,"SOURCE_REJECTED",true],[1,"EXPLICIT_UNINVOKED",false],[2,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[3,"SOURCE_REJECTED",true],[4,"SOURCE_REJECTED",true],[5,"SOURCE_REJECTED",true],[6,"EXPLICIT_UNINVOKED",false],[7,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[8,"SOURCE_AND_TYPE_PASS_CANDIDATE",true]],"all nine exact actual source dispositions");
 exact(B.actual_summary.source_dispositions,obs.source_dispositions,"bound summary preserves entire dispositions");
 for(const c of obs.admitted_candidates){
   const t=plan.targets[c.index],prefix="source_"+c.index,tf=prefix+"_public_types";
   exact([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"actual candidate whole source/driver/type scope "+c.index);
   exact([members.get(prefix+"/SOURCE.lean.txt"),members.get(tf+"/AUDIT.lean.txt")],[t.source,t.public_type_audit.source],"candidate literal source/driver member "+c.index);
   exact([members.get(c.object_member.path),members.get(c.type_object_member.path)],[c.object,c.type_object_member.pin],"both whole original source/type objects "+c.index);
   record(c.object.bytes>0&&c.type_object_member.pin.bytes>0,"positive current original objects "+c.index);
   exact(c.printed_axioms.map(a=>a.declaration),t.audits,"full ordered printed audit names "+c.index);
   record(c.printed_axioms.every(a=>a.axioms.every(x=>plan.allowed_axioms.includes(x))&&!a.axioms.includes("sorryAx")),"standard actual axiom set "+c.index);
 }
 exact(obs.admitted_candidates.reduce((n,c)=>n+c.object.bytes,0),3859552,"exact prospective new source object bytes");
 exact([prior.providers.length,prior.counts.total_object_bytes,ledger.count],[195,105690600,1130],"existing actual authority stays current");
 for(const s of uninvoked)record(!ledger.excluded_source_ids.includes(s.source.git_blob),"uninvoked remains currently eligible "+s.index);
 return {schema:"P196_NATIVE37_ADOPTER_STATIC_CHECKS_V1",status:"CLOSED_PREPARE_ONLY",comparisons:checks.length,findings:[],checks,metadata_summary:metadataSummary,
 prospective_only:{providers:198,current:1137,new_source_object_bytes:3859552,total_source_object_bytes:109550152,types:13,audits:13},
 actual_adopter_invocations:0,actual_observer_invocations:0,source_type_provider_invocations:0,original_endpoint_requests:0,refs:0,
 scope:"Whole immutable input metadata validation and bounded source comparison only. Neither buildFinite196Native37Adoption nor an observer/compiler/original endpoint is invoked; no new authority records are constructed."};
}