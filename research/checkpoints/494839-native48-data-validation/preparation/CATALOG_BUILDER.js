function buildRootData48InertCatalog(prior, priorPin, additions, selectorPin, authority, H) {
  const eq=H.equal, docs=new Map(), checks=[];
  const check=(name,ok)=>{checks.push({name,ok:ok===true});if(!ok)throw Error(name);};
  check("Prior complete catalog cardinality", prior.documents.length===777 && prior.document_count===777);
  check("Prior complete catalog bytes", prior.documents.reduce((s,x)=>s+x.pin.bytes,0)===124685257 && prior.document_bytes===124685257);
  const valid=p=>p&&/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0;
  for(const row of prior.documents) {
    check("Retained pin "+row.pin.git_blob, valid(row.pin)&&!docs.has(row.pin.git_blob));
    docs.set(row.pin.git_blob,JSON.parse(JSON.stringify(row)));
  }
  for(const {pin,role} of additions) {
    check("Additional pin "+role, valid(pin)&&typeof role==="string");
    if(docs.has(pin.git_blob)) {
      const row=docs.get(pin.git_blob);
      check("Consistent pin "+role,eq(row.pin,pin));
      if(!row.roles.includes(role))row.roles.push(role);
    } else docs.set(pin.git_blob,{pin,roles:[role]});
  }
  for(const row of prior.documents) {
    const r=docs.get(row.pin.git_blob);
    check("Whole retained catalog prefix "+row.pin.git_blob,eq(r.pin,row.pin)&&eq(r.roles.slice(0,row.roles.length),row.roles));
  }
  const documents=[...docs.values()].sort((a,b)=>a.pin.git_blob.localeCompare(b.pin.git_blob));
  const result={
    schema:"P196_ROOT_DATA48_INERT_CATALOG_PREPARATION_V1",
    status:"INCOMPLETE_INERT_CATALOG_NOT_EXECUTABLE",
    unchanged_checker:{git_blob:"424020fe9660fabdc394caa1816be8aa7ae6da83",bytes:26859,sha256:"6dd12690608a662f36798c908f1f07d930f9dfca163c14be5861124d74740140"},
    historical_catalog_input:priorPin, historical_documents_retained:777,
    documents, document_count:documents.length, document_bytes:documents.reduce((s,r)=>s+r.pin.bytes,0),
    exact_selection:selectorPin,current_authority:authority,
    pending_bindings:["current233 complete supplier/parent documents","final full-peer-reviewed controller48 and manifest48","whole controller inverse and selected assertions","final executable spec and isolated workflow/publisher"],
    current_controls:null,actual_invocations:0, source_invocations:0,driver_invocations:0,
    automatic_retry:false
  };
  return {result,checks,comparisons:checks.length,findings:checks.filter(x=>!x.ok)};
}
