function checkNative40Current208Suppliers(I,H){
  const checks=[];
  function ok(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  function exact(name,a,b){ok(name,H.equal(a,b));}
  function read(w,name){exact(name+".complete_identity",H.textPin(w.raw),w.pin);return JSON.parse(w.raw);}
  const P=read(I.authority.providers,"authority.providers"),C=read(I.authority.current,"authority.current"),A=read(I.authority.adoption,"authority.adoption"),R=read(I.authority.ratification,"authority.ratification"),old=read(I.prior205,"prior205"),map=read(I.tuple_map,"retained_six_tuple_map");
  exact("ratified_exact_authority",R.actual_authority,{providers:I.authority.providers.pin,current:I.authority.current.pin,adoption:I.authority.adoption.pin});
  exact("ratified_dimensions",[R.providers,R.current_source_exclusions,R.total_object_bytes],[208,1152,119365528]);
  exact("provider_dimensions",[P.providers.length,P.counts.total_object_bytes],[208,119365528]);
  exact("provider_adoption_current",[P.adoption,P.current1152],[I.authority.adoption.pin,I.authority.current.pin]);
  exact("current_adoption",C.native39_adoption,I.authority.adoption.pin);
  exact("current_exact_1152",[C.count,C.excluded_source_ids.length,C.entered_native39_count],[1152,1152,6]);
  exact("prior205_pin",P.retained_actual205,I.prior205.pin);
  exact("all_first205_complete_rows",P.providers.slice(0,205),old.providers);
  exact("new_three_rows",P.providers.slice(205),A.source_and_type_admissions);
  exact("actual_candidate_indices",A.source_and_type_admissions.map(x=>x.index),[1,2,4]);
  exact("actual_consumed_six",A.consumed.length,6);
  ok("unique208_modules",new Set(P.providers.map(x=>x.module)).size===208);
  exact("all_object_bytes",P.providers.reduce((s,x)=>s+x.object.bytes,0),119365528);
  exact("seven_subjects",I.subjects.length,7);
  const tuples=I.subjects.map(s=>s.tuple),byModule=new Map(tuples.map(t=>[t.module,t]));
  const ownerRows=new Map(),subjects=[];
  for(const s of I.subjects){
    const t=s.tuple,a=read(s.API,t.key+".API"),g=read(s.closure,t.key+".closure");
    exact(t.key+".retained_API_pin",s.API.pin,t.API);exact(t.key+".retained_closure_pin",s.closure.pin,t.closure);
    exact(t.key+".API_subject",[a.subject.module,a.subject.source,a.subject.driver],[t.module,t.source,t.driver]);
    exact(t.key+".API_closure",a.dependency_closure,t.closure);
    exact(t.key+".full_source_identity",H.textPin(a.subject.full_source_utf8),t.source);
    exact(t.key+".full_driver_identity",H.textPin(a.subject.full_driver_utf8),t.driver);
    exact(t.key+".ordered_audits",a.ordered_axiom_audits,t.ordered_audits);
    exact(t.key+".type_audit_counts",[a.public_types.length,a.ordered_axiom_audits.length],[t.public_type_count,t.ordered_audit_count]);
    exact(t.key+".closure_root",g.root,t.module);
    ok(t.key+".own_source_not_admitted",!P.providers.some(p=>p.module===t.module||p.source.git_blob===t.source.git_blob));
    ok(t.key+".own_source_unconsumed",!C.excluded_source_ids.includes(t.source.git_blob));
    if(t.index<6){
      const prior=map.subjects[t.index];
      exact(t.key+".six_tuple_identity",[t.module,t.source,t.driver,t.API,t.peer,t.closure],[prior.module,prior.source,prior.driver,prior.API,prior.peer,prior.closure]);
      const peer=read(s.peer,t.key+".peer");
      exact(t.key+".retained_peer_pin",s.peer.pin,t.peer);
      exact(t.key+".peer_subject",[peer.subject.module,peer.subject.source,peer.subject.driver,peer.subject.API],[t.module,t.source,t.driver,t.API]);
      exact(t.key+".peer_status",peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
      exact(t.key+".peer_findings",peer.findings,[]);
    }
    const nodeModules=new Set(g.nodes.map(n=>n.module));
    ok(t.key+".unique_closure_modules",nodeModules.size===g.nodes.length);
    const qualified=[],pending=[];let own=0;
    for(let ni=0;ni<g.nodes.length;ni++){
      const n=g.nodes[ni],lab=t.key+".node"+ni;
      exact(lab+".literal_source",H.textPin(n.full_source_utf8),n.source);
      if(n.module===t.module){own++;exact(lab+".own_source",n.source,t.source);exact(lab+".own_object_absent",n.object,null);continue;}
      const pi=P.providers.findIndex(p=>p.module===n.module);
      if(pi>=0){
        const row=P.providers[pi];
        exact(lab+".current_source",row.source,n.source);
        if(n.object!==null&&n.object!==undefined)exact(lab+".retained_object",row.object,n.object);
        ok(lab+".positive_object",row.object.bytes>0);
        const key=n.module;
        const owner={module:n.module,authority:I.authority.providers.pin,path:["providers",pi],source:row.source,object:row.object,complete_record_sha256:H.textPin(JSON.stringify(row,null,2)+"\n").sha256,record_serialization:"JSON.stringify(exact provider row,null,2) plus newline"};
        if(ownerRows.has(key))exact(lab+".same_current_owner",ownerRows.get(key),owner);else ownerRows.set(key,owner);
        qualified.push({module:n.module,closure_node_path:["nodes",ni],provider_path:["providers",pi],historical_status:n.status,current_status:"QUALIFIED_ACTUAL208",newly_qualified_since_snapshot:n.object===null||n.object===undefined});
      }else{
        const parent=byModule.get(n.module);
        ok(lab+".exact_same_batch_parent_exists",!!parent);
        exact(lab+".same_batch_source",n.source,parent.source);
        exact(lab+".same_batch_object_absent",n.object,null);
        const q=n.qualification;
        exact(lab+".same_batch_driver",q.driver,parent.driver);
        exact(lab+".same_batch_API",q.API,parent.API);
        exact(lab+".same_batch_peer",q.peer,parent.peer);
        if(q.closure)exact(lab+".same_batch_closure",q.closure,parent.closure);
        ok(lab+".parent_precedes_child",parent.index<t.index);
        pending.push({module:n.module,closure_node_path:["nodes",ni],source:parent.source,driver:parent.driver,API:parent.API,peer:parent.peer,closure:parent.closure,status:"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",object:null});
      }
    }
    exact(t.key+".one_own_node",own,1);
    for(const edge of g.edges)ok(t.key+".closed_import_edge."+edge.from+"."+edge.to,nodeModules.has(edge.from)&&nodeModules.has(edge.to));
    subjects.push({index:t.index,key:t.key,module:t.module,source:t.source,driver:t.driver,API:t.API,closure:t.closure,peer:t.peer,full_type_packet:t.full_type_packet,public_type_count:t.public_type_count,ordered_audit_count:t.ordered_audit_count,historical_authority:a.current_authority,qualified,pending,own_status:"SOURCE_ONLY_UNCOMPILED",counts:{qualified:qualified.length,pending:pending.length,own:1,total:g.nodes.length}});
  }
  const product=subjects.find(s=>s.key==="productive");
  exact("Productive_has_no_pending_imports",product.pending,[]);
  const lang=product.qualified.find(q=>q.module==="P196.OriginalMotifScalarAliasLanguage");
  ok("Productive_Language_actual39_row205",!!lang&&lang.provider_path[1]===205);
  exact("Minimal_exact_pending_parents",subjects.find(s=>s.key==="minimal").pending.map(p=>p.module).sort(),["P196.OriginalMotifScalarLeftStockPositive","P196.OriginalMotifScalarPrefixStrip"].sort());
  exact("Middle_exact_pending_parent",subjects.find(s=>s.key==="middle").pending.map(p=>p.module),["P196.OriginalMotifScalarCoreProjection"]);
  exact("total_types_audits",[subjects.reduce((n,s)=>n+s.public_type_count,0),subjects.reduce((n,s)=>n+s.ordered_audit_count,0)],[21,21]);
  return {schema:"P196_NATIVE40_SEVEN_CURRENT208_ADDITIVE_SUPPLIER_QUALIFICATION_V1",status:"EXACT_CURRENT208_SUPPLIER_JOIN_NO_SUBJECT_AMENDMENT",authority:{providers:I.authority.providers.pin,current:I.authority.current.pin,adoption:I.authority.adoption.pin,ratification:I.authority.ratification.pin},retained_six_tuple_map:I.tuple_map.pin,subjects,qualified_owner_rows:[...ownerRows.values()].sort((a,b)=>a.path[1]-b.path[1]),counts:{subjects:7,full_public_types:21,ordered_audits:21,unique_qualified_owners:ownerRows.size,pending_import_edges:subjects.reduce((n,s)=>n+s.pending.length,0)},checks,comparisons:checks.length,findings:[],scope:"Additive qualification only. Every frozen source, driver, API, closure, type and audit remains literal. Complete retained provider rows remain unchanged. Productive Language now uses the actual Native39 object. Core to Middle and LeftStock plus Strip to Minimal remain pending same-batch dependencies, with no invented objects.",middle_own_peer:"Root final full peer is separate and was pending when this supplier-only adjunct was constructed.",execution:{compiler:0,source:0,driver:0,native:0,original_endpoints:0,refs:0}};
}