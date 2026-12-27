function reviewHead13Projection(input){
  const checks=[];
  const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
  const eq=(a,b)=>canonical(a)===canonical(b);
  const check=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
  const by=a=>new Map(a.map(r=>[r.module,r]));
  const m=input.manifest,o=input.originals,b=input.baseline,g=input.graph;
  const mm=by(m.import_records),om=by(o.records),gm=by(g.records),ob=by(input.originalBasis.records);
  const ptr=(obj,p)=>p.split("/").slice(1).reduce((v,k)=>v[k.replace(/~1/g,"/").replace(/~0/g,"~")],obj);
  const ext=n=>n==="Std"||n.startsWith("Lean.");
  check("counts",eq(m.counts,{total_modules:59,originals:57,foundation_originals:50,other_originals:7,pending_subjects:2,prints:6}));
  check("all module names unique",mm.size===59&&om.size===57);
  check("two exact subjects",eq(m.new_subject_order,m.new_subjects.map(r=>r.module))&&m.new_subjects.length===2);
  check("subject identities",eq(m.new_subjects.map(r=>r.source.git_blob),["aae0c901180388357bd8b121e9a3e6ca0e0172a5","264253b7588b9f458950a9e7e0db65d7d444795d"]));
  check("subject status remains not invoked",m.new_subjects.every(r=>r.source_status==="NOT_INVOKED"));
  check("original order exact",eq(m.original_order,m.dependency_order.filter(n=>om.has(n))));
  check("original record order exact",eq(o.records.map(r=>r.module),m.original_order));
  const seen=new Set(),active=new Set(),order=[],external=new Set(),missing=[];
  const visit=n=>{if(ext(n)){external.add(n);return;}if(seen.has(n))return;if(active.has(n))throw Error("cycle "+n);const r=mm.get(n);if(!r){missing.push(n);return;}active.add(n);r.imports.forEach(visit);active.delete(n);seen.add(n);order.push(n);};
  visit(m.root);
  check("exact full dependency order",eq(order,m.dependency_order));
  check("no missing imports",missing.length===0&&m.missing_imports.length===0);
  check("toolchain-only external imports",eq([...external].sort(),m.external_toolchain_modules));
  check("all records reachable",seen.size===59);
  for(const r of m.import_records){
    check(r.module+" recorded source digest",typeof r.source.sha256==="string"&&/^[a-f0-9]{64}$/.test(r.source.sha256));
    check(r.module+" dependency order",r.imports.every(n=>ext(n)||order.indexOf(n)<order.indexOf(r.module)));
    if(om.has(r.module)){
      check(r.module+" baseline exact imports",eq(r.imports,b.imports[r.module]));
      check(r.module+" graph exact imports",eq(r.imports,gm.get(r.module)?.imports));
      check(r.module+" graph source identity",eq(r.source,gm.get(r.module)?.source));
      check(r.module+" original-only disposition",r.disposition==="RETAINED_ORIGINAL_IMPORT_ONLY");
      check(r.module+" no pending dependency",r.imports.every(n=>ext(n)||om.has(n)));
    } else {
      check(r.module+" pending disposition",r.disposition==="PENDING_NEW_SOURCE");
    }
  }
  for(const r of o.records){
    const original=ptr(b,r.evidence.json_pointer),isForward=r.module===input.forwardProposal.current_official_original_row.module;
    check(r.module+" baseline pointer pin",eq(r.evidence.container,input.baselinePin));
    check(r.module+" raw identity present",Number.isSafeInteger(r.record.object.bytes)&&r.record.object.bytes>0&&/^[a-f0-9]{64}$/.test(r.record.object.sha256));
    check(r.module+" source hash bound",r.source.sha256===(r.record.source?.sha256||r.record.source_sha256));
    check(r.module+" current compile disabled",r.new_source_compile_requested===false);
    check(r.module+" raw gate retained",typeof r.raw_gate==="string"&&r.raw_gate.length>0);
    if(isForward){
      check(r.module+" exact official replacement",eq(r.record,input.forwardProposal.current_official_original_row));
      check(r.module+" entire historical original retained",eq(r.historical_original_record,ob.get(r.module)));
      check(r.module+" historical baseline pointer exact",eq(r.historical_original_record.record,original));
      check(r.module+" identical source and raw object",eq(r.record.source,original.source)&&eq(r.record.object,original.object));
      check(r.module+" explicit current approval",input.forwardRelease.status==="RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE");
      check(r.module+" published exact official custody",input.forwardPublication.status==="PUBLISHED_EXACT_REFERENCE"&&input.forwardPublication.commit===r.record.transport.retained_commit);
      check(r.module+" official raw gate not waived",r.raw_gate==="BOUNDED_OFFICIAL_GZIP_DECODE_AND_COMPLETE_RAW_IDENTITY_REQUIRED_BEFORE_INSTALL");
    } else {
      check(r.module+" full original record unchanged",eq(r.record,original));
      check(r.module+" full previous reuse row unchanged",eq(r,ob.get(r.module)));
      check(r.module+" qualification unchanged",r.qualification===original.qualification);
    }
  }
  check("50 foundation originals",o.records.filter(r=>r.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY").length===50);
  check("7 nonfoundation originals",o.records.filter(r=>r.qualification!=="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY").length===7);
  check("41 inherited SHA-only source records explicitly retained",o.records.filter(r=>!r.source.git_blob).length===41);
  check("no Native195 unresolved original adoption",m.qualifications.native195_unadopted_intersection.length===0&&g.qualifications.native195_successful_processes_not_adopted_as_originals.every(n=>!seen.has(n)));
  check("canonical and ledger status unchanged",m.qualifications.canonical_acceptance===false&&m.qualifications.ledger_adoption===false);
  for(const s of input.sources){
    const r=mm.get(s.module);
    check(s.module+" full source pin exact",eq(s.pin,r.source));
    const imports=[...s.text.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
    check(s.module+" exact source header imports",eq(imports,r.imports));
    if(!om.has(s.module)){
      const namespaces=[...s.text.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(x=>x[1]);
      check(s.module+" single exact printed namespace",namespaces.length===1);
      const prints=[...s.text.matchAll(/^#print\s+axioms\s+(\S+)\s*$/gm)].map(x=>x[1].includes(".")?x[1]:namespaces[0]+"."+x[1]);
      check(s.module+" all print commands",eq(prints,r.prints));
    }
  }
  check("available full headers verified",input.sources.length===18);
  check("new source peer reused",input.sourcePeer.checks===5001&&input.sourcePeer.source_status==="NOT_INVOKED");
  check("old cone peer status preserved as history",m.source_math_status==="AUTHOR_PACKET_FROZEN_INDEPENDENT_PEER_PENDING");
  check("corrected called API bound",input.sourcePeer.corrected_api.git_blob==="874f381826585eb190c649b928af4f26446ee8cf");
  return {schema:"p196-head13-independent-cone-review-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,counts:m.counts,full_source_headers:input.sources.length,metadata_import_lists:59,inherited_sha_only_source_records:41,source_peer:input.sourcePeer,boundary:{metadata_only:true,source_edits:0,mathematical_predicate_evaluations:0,compiler_invocations:0,controller_or_fixture_invocations:0,raw_object_reads:0,original_endpoint_access:0,active_small11_changed:false}};
}
