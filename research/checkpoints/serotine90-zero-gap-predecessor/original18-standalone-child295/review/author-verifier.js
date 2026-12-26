function verifyOriginal18Child295Source(I) {
  "use strict";
  const checks = [];
  const J = I.inverse, pool = J.source_pool;
  const U = new Function(pool[I.byte_utility.git_blob] + ";return P196RawDataBytes;")();
  const L = new Function(pool[I.parser.git_blob] +
    ";return {maskComments,declaration,binders,normalized};")();
  const memo = new Map();
  function ck(label, pass, evidence = null) { checks.push({label, pass: !!pass, evidence}); }
  function identity(body) {
    if (!memo.has(body)) memo.set(body, U.rawIdentity(U.utf8Encode(body, U.LIMITS.logical_record_bytes)));
    return memo.get(body);
  }
  function sorted(value) {
    if (Array.isArray(value)) return value.map(sorted);
    if (value && typeof value === "object")
      return Object.fromEntries(Object.keys(value).sort().map(k => [k, sorted(value[k])]));
    return value;
  }
  function same(a,b) { return JSON.stringify(sorted(a)) === JSON.stringify(sorted(b)); }
  function sets(a,b) { return same([...a].sort(), [...b].sort()); }
  function pin(r) { return r.computed_git_blob || r.git_blob; }
  function byteMatch(a,b) {
    return a.bytes === b.bytes && a.sha256 === b.sha256 &&
      (!pin(b) || pin(a) === pin(b));
  }
  function raw(ref) { if (typeof pool[ref] !== "string") throw Error("Missing full text " + ref); return pool[ref]; }
  function data(ref) { return U.parseLosslessJSON(raw(ref)).value; }
  function resolve(value, path) {
    for (const key of path) {
      if (!value || typeof value !== "object" || !(key in value)) return false;
      value = value[key];
    }
    return true;
  }
  function paths(text, alias) {
    const esc = alias.replace(/[.*+?^{}()|[\]\\$]/g, "\\$&");
    const rx = new RegExp("\\b" + esc + "((?:\\[\"[A-Za-z_0-9-]+\"\\])+)", "g");
    const rows = [...text.matchAll(rx)].map(m => [...m[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]));
    return [...new Map(rows.map(p=>[p.join("."),p])).values()];
  }
  function checkPaths(label, text, alias, value) {
    for (const p of paths(text, alias)) ck(label + " " + alias + "." + p.join("."), resolve(value,p));
  }
  function method(text,name) {
    const lines=text.split("\n"), start=lines.findIndex(x=>new RegExp("^    def "+name+"\\b").test(x));
    if(start<0)throw Error("Missing method "+name);
    let end=start+1;while(end<lines.length&&!/^    def /.test(lines[end]))end++;
    return lines.slice(start,end).join("\n");
  }
  function lexicalPython(text) {
    const pairs={")":"(","]":"[","}":"{"}, stack=[];
    let i=0, line=1;
    while(i<text.length){
      const ch=text[i];
      if(ch==="\n"){line++;i++;continue;}
      if(ch==="#"){while(i<text.length&&text[i]!=="\n")i++;continue;}
      if(ch==="'"||ch==='"'){
        const q=ch, triple=text.slice(i,i+3)===q.repeat(3), width=triple?3:1;
        i+=width;let closed=false;
        while(i<text.length){
          if(text[i]==="\\"){i+=2;continue;}
          if(text.slice(i,i+width)===q.repeat(width)){i+=width;closed=true;break;}
          if(text[i]==="\n"){if(!triple)return {ok:false,line,error:"newline in ordinary string"};line++;}
          i++;
        }
        if(!closed)return {ok:false,line,error:"unclosed string"};
        continue;
      }
      if("([{".includes(ch))stack.push({ch,line});
      else if(")]}".includes(ch)){const prev=stack.pop();if(!prev||prev.ch!==pairs[ch])return {ok:false,line,error:"delimiter mismatch"};}
      i++;
    }
    return {ok:stack.length===0,line,open:stack};
  }
  const body = name => raw(I.selected[name]);
  const G=body("standalone/standalone_gate.py"), W=body("run_child295.py");
  const Acode=body("child295_intake.py"), Ccode=body("collect_child295.py");
  const S=JSON.parse(body("original295-spec.json")), Q=JSON.parse(body("standalone/scope.json"));
  const B=JSON.parse(body("run-binding.template.json"));
  ck("exact selected control set", sets(Object.keys(I.selected),[
    "standalone/standalone_gate.py","standalone/scope.json","child295_intake.py",
    "run_child295.py","original295-spec.json","run-binding.template.json","collect_child295.py"]));
  ck("fixed selected scope and standalone", I.selected["standalone/scope.json"]==="821468971a2d208f998f649fda832922410da6ca"&&
    I.selected["standalone/standalone_gate.py"]==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  for(const [ref,text] of Object.entries(pool))
    ck("full source-pool identity "+ref, identity(text).computed_git_blob===ref);
  let stageCount=0, positionCount=0, unchanged=0;
  const publicationPaths=new Set();
  for(const f of J.files){
    ck("unique complete file "+f.filename,!publicationPaths.has(f.filename));publicationPaths.add(f.filename);
    ck("full after identity "+f.filename,byteMatch(identity(raw(f.after_ref)),f.after));
    let current=raw(f.before_ref),initial=current;
    if(f.before_ref===f.after_ref)unchanged++;
    for(let n=0;n<f.stages.length;n++){
      const st=f.stages[n];stageCount++;positionCount+=st.positions.length;
      ck("stage before "+f.filename+"/"+n,current===raw(st.before_ref));
      for(const pos of [...st.positions].sort((a,b)=>b.offset_utf16-a.offset_utf16)){
        const old=pos.old_ref!==undefined?raw(pos.old_ref):pos.old;
        const next=pos.new_ref!==undefined?raw(pos.new_ref):pos.new;
        ck("literal forward span "+f.filename+"/"+n+"/"+pos.offset_utf16,
          current.slice(pos.offset_utf16,pos.offset_utf16+old.length)===old);
        current=current.slice(0,pos.offset_utf16)+next+current.slice(pos.offset_utf16+old.length);
      }
      ck("stage after "+f.filename+"/"+n,current===raw(st.after_ref));
    }
    ck("complete forward "+f.filename,current===raw(f.after_ref));
    for(let n=f.stages.length-1;n>=0;n--){
      const st=f.stages[n];
      for(const pos of [...st.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16)){
        const old=pos.old_ref!==undefined?raw(pos.old_ref):pos.old;
        const next=pos.new_ref!==undefined?raw(pos.new_ref):pos.new;
        ck("literal inverse span "+f.filename+"/"+n+"/"+pos.offset_utf16,
          current.slice(pos.offset_utf16,pos.offset_utf16+next.length)===next);
        current=current.slice(0,pos.offset_utf16)+old+current.slice(pos.offset_utf16+next.length);
      }
      ck("inverse stage "+f.filename+"/"+n,current===raw(st.before_ref));
    }
    ck("complete inverse "+f.filename,current===initial);
  }
  ck("thirty full pairs and exact thirteen/fifteen inverse totals",
    J.file_count===30&&J.files.length===30&&stageCount===13&&positionCount===15&&unchanged===22&&
    J.stage_count===stageCount&&J.literal_position_count===positionCount);
  ck("all thirty publication paths exactly bound",I.publication_files.length===30&&
    sets(I.publication_files.map(f=>f.filename),[...publicationPaths]));
  for(const f of I.publication_files){
    ck("complete publication path "+f.filename,
      f.path===I.publication_directory+"/"+f.filename&&byteMatch(identity(raw(f.body_ref)),f));
  }
  const nodes=Object.fromEntries(Q.source_nodes.map(n=>[n.module,n]));
  const order=Object.fromEntries(Q.topological_order.map((n,k)=>[n,k]));
  ck("fixed25 source nodes and topological coverage",Q.source_nodes.length===25&&
    new Set(Q.topological_order).size===25&&sets(Object.keys(nodes),Q.topological_order));
  let edges=0;
  for(const n of Q.source_nodes){
    const source=raw(n.git_blob);
    ck("literal project source "+n.module,byteMatch(identity(source),n));
    const imports=[...L.maskComments(source).matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    ck("exact full source import list "+n.module,same(imports,n.imports));
    for(const dep of imports){if(dep==="Std")continue;edges++;
      ck("closed earlier project import "+n.module+" -> "+dep,!!nodes[dep]&&order[dep]<order[n.module]);}
    ck("no new unsafe proof placeholder "+n.module,
      !/\b(?:sorry|admit|unsafe|axiom)\b/.test(L.maskComments(source).replace(/#print axioms/g,"")));
  }
  ck("fixed37 project-source edges",edges===37);
  const repair=I.shared_source_repair;
  ck("single exact external295 repair",raw(repair.selected_source)===
    raw(repair.prior_source).slice(0,repair.offset_utf16)+repair.inserted_text+
    raw(repair.prior_source).slice(repair.offset_utf16)&&repair.inserted_text==="if_false, ");
  ck("both current shared-source selections use820",
    Q.targets[0].git_blob===repair.selected_source&&
    nodes["P196Research82.Source35OriginalRowIdentification"].git_blob===repair.selected_source);
  ck("failed prior supplier kept explicitly as history",
    S.resolved_source_activation_blockers.length>0&&S.source_activation_blockers.length===0&&
    JSON.stringify(S.resolved_source_activation_blockers).includes(repair.prior_source)&&
    S.shared_source_amendment!==undefined);
  const endpointRows=[];
  for(const r of [...Q.infrastructure,...Q.targets]){
    const source=raw(r.git_blob||r.source.git_blob),audit=raw(r.audit.git_blob);
    ck("source and output parents already coincide "+r.module,
      r.context_source.slice(0,r.context_source.lastIndexOf("/"))===
      r.context_object.slice(0,r.context_object.lastIndexOf("/")));
    ck("literal audit identity "+r.module,byteMatch(identity(audit),r.audit));
    ck("actual audit tokens contain no doc comment "+r.module,!audit.includes("/--"));
    for(const e of r.full_statements){
      ck("literal complete source statement "+e.endpoint,
        (e.source_delimiter!==undefined&&source.includes(e.full_header+e.source_delimiter))||
        source.includes(e.full_header+" := by")||source.includes(e.full_header+":= by"));
      ck("full source binder list "+e.endpoint,same(L.binders(e.full_header),e.arguments)&&
        (e.explicit_arguments===undefined||e.explicit_arguments===e.arguments.length));
      if(Q.targets.includes(r)){
        const header=e.audit_header.replace(/^theorem __audit[0-9]+/,"example");
        ck("literal complete imported statement "+e.endpoint,
          audit.includes(header+" := by")||audit.includes(header+":= by"));
        ck("literal full theorem application "+e.endpoint,L.normalized(audit).includes(L.normalized(e.audit_application)));
        endpointRows.push({module:r.module,endpoint:e.endpoint,arguments:e.explicit_arguments});
      } else {
        ck("unchanged infrastructure audit covers full supplied endpoint "+e.endpoint,audit.includes(e.endpoint));
      }
    }
    const execution=audit+(r.audit_print_suffix||"");
    ck("literal full execution audit "+r.module,byteMatch(identity(execution),r.audit_execution||r.audit));
  }
  ck("six modules eight full endpoints110 arguments",
    Q.targets.length===6&&endpointRows.length===8&&endpointRows.reduce((n,r)=>n+r.arguments,0)===110&&
    same(endpointRows.map(r=>r.arguments),[7,17,17,14,9,10,18,18]));
  ck("unchanged four infrastructure sources zero new mathematical credit",
    Q.infrastructure.length===4&&Q.infrastructure.every(r=>r.new_mathematical_endpoint_credit===0&&r.canonical_replay_key===null));
  ck("all23 exact static inputs and supplied original audits",S.static_inputs.length===23&&
    new Set(S.static_inputs.map(r=>r.input_path)).size===23);
  for(const r of S.static_inputs){
    ck("static input byte identity "+r.input_path,byteMatch(identity(raw(pin(r.record))),r.record));
    ck("static input publication route "+r.input_path,
      r.repo_path===I.publication_directory+"/inputs/"+r.input_path);
  }

  const raw295={};
  for(const [name,record]of Object.entries(I.raw_actual295)){
    const text=raw(pin(record));raw295[name]=U.parseLosslessJSON(text).value;
    ck("whole raw295 identity "+name,byteMatch(identity(text),record));
    ck("raw295 member specification "+name,byteMatch(identity(text),S.raw_members[name].record));
  }
  const A=raw295.acceptance, CR=raw295.canonical, F=raw295.imported, T=raw295.intake, M=raw295.bound_manifest;
  const H=JSON.parse(raw(pin(I.raw295_producer_handoff)));
  ck("accepted actual295 complete raw statuses",
    A.status==="NINE_FIRST_AND_TEN_FULL_STATEMENTS_ACCEPTED"&&CR.status==="passed"&&
    F.status==="ALL_TEN_FULL_IMPORTED_EXAMPLES_PASSED"&&T.status==="ACCEPTED37_259_PRODUCTS_READY_FOR9_FIRSTS");
  for(const [name,value]of Object.entries({acceptance:A,canonical:CR,imported:F,intake:T}))
    ck("actual raw current source join "+name,value.source_commit===S.parent.source_commit);
  ck("actual295 original base joins",A.base_commit===S.parent.base_commit&&T.base_commit===S.parent.base_commit&&
    CR.base===S.parent.base_commit&&M.base_commit===S.parent.base_commit);
  ck("actual295 provider identifiers remain measured original",
    S.parent.source_commit==="1f6499c8a51ac0b19f843897c4ef9e30724e27e6"&&
    S.parent.run_id===52011149153&&S.parent.job_id===160813593027&&S.parent.attempt===1&&
    S.parent.artifact.id===17936872470&&S.parent.artifact.bytes===2625312658&&
    S.parent.artifact.sha256==="bdc3083b3458bd5ed66e501152f42667418b37fe8241d3b84f740eb1d48cf1c8");
  ck("actual295 held independent authority joins",
    S.parent.independent_acceptance===I.original_actual295_acceptance_index&&
    S.parent.root_independent_reproduction===I.root_actual295_reproduction&&
    S.parent.producer_handoff===pin(I.raw295_producer_handoff));
  ck("actual295 nine build FIRST and full10/143 authority",
    A.new_builds===9&&A.first_same_object_replays===9&&A.full_source_audits===10&&
    A.full_imported_examples===10&&A.explicit_arguments===143&&
    A.old_source_compilations===0&&A.old_kernel_replays===0&&A.synthetic_ledger_entries===0&&
    A.old_original_provider_acquisitions===0&&A.historical_semantic_controller_calls===0);
  ck("canonical all four phases passed",sets(Object.keys(CR.phases),["rules","build","kernel_replay","axioms"])&&
    Object.values(CR.phases).every(v=>v.status==="passed"));
  ck("canonical original FIRST keys exactly nine",same(CR.phases.kernel_replay.accepted_module_keys,A.accepted_module_keys)&&
    CR.phases.kernel_replay.module_count===9&&CR.phases.kernel_replay.requested_replay_count===9&&
    CR.phases.kernel_replay.accepted_unchanged_count===0&&CR.phases.kernel_replay.incomplete_count===0&&
    CR.phases.kernel_replay.batch_size===1&&CR.phases.kernel_replay.errors.length===0);
  ck("canonical requested builds sorted exact nine",same(CR.requested_build_modules,[...A.target_modules].sort())&&A.target_modules.length===9);
  ck("canonical standard axiom ceiling unchanged",sets(CR.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
  ck("whole manifest source and endpoint maps are exact",
    same(M.targets,S.exact_target_sources)&&same(M.endpoints,S.exact_endpoints)&&
    same(M.audit_public_types,S.complete_public_types)&&same(M.audit_result_types,S.complete_result_types)&&
    same(M.audit_explicit_argument_counts,S.explicit_argument_counts));
  ck("complete acceptance public statements and caller counts",
    same(A.complete_source_public_types,S.complete_public_types)&&same(A.public_result_types,S.complete_result_types)&&
    same(A.explicit_endpoint_argument_counts,S.explicit_argument_counts)&&
    same(T.full_public_types,S.complete_public_types)&&same(T.full_result_types,S.complete_result_types));
  ck("held current raw acceptance joins every raw receipt",
    byteMatch(A.canonical_report,I.raw_actual295.canonical)&&
    byteMatch(A.full_imported_audits,I.raw_actual295.imported)&&
    byteMatch(A.intake,I.raw_actual295.intake)&&byteMatch(A.manifest,I.raw_actual295.bound_manifest)&&
    byteMatch(A.after,S.raw_members.after.record)&&
    byteMatch(A.canonical_log,S.raw_members.canonical_log.record));
  const allKeys={...A.retained_accepted_keys,...A.accepted_module_keys};
  ck("full37 plus actual9 descriptor map without replacement",
    Object.keys(A.retained_accepted_keys).length===37&&Object.keys(A.accepted_module_keys).length===9&&
    Object.keys(allKeys).length===46&&same(allKeys,S.all46_module_keys)&&
    same(A.retained_accepted_keys,S.old37_module_keys)&&same(A.accepted_module_keys,S.actual9_module_keys));
  for(const [module,key]of Object.entries(S.all46_module_keys))
    ck("actual whole carrier descriptor "+module,allKeys[module]===key&&/^[0-9a-f]{64}$/.test(key));
  ck("genuine current and historical ledger identities remain distinct",
    byteMatch(A.current_ledger,S.current_ledger.record)&&byteMatch(F.ledger_before,S.current_ledger.record)&&
    same(F.ledger_before,F.ledger_after)&&byteMatch(A.genuine_parent_ledger,S.current_ledger.parent_record)&&
    S.current_ledger.record.bytes===16516&&S.current_ledger.parent_record.bytes===15176&&
    pin(S.current_ledger.record)!==pin(S.current_ledger.parent_record));
  ck("Foundation descriptor exists while actual ledger membership remains absent",
    S.current_ledger.foundation_must_be_absent===true&&S.current_ledger.scoped_descriptor_count===46&&
    S.current_ledger.scoped_membership_count===45&&A.foundation_key_present_in_current_ledger===false&&
    T.foundation_key_present_in_genuine_ledger===false&&
    S.all46_module_keys[S.current_ledger.foundation]===S.current_ledger.foundation_descriptor_key);
  const productRecords={...A.original_authority.product_records,...A.fresh_product_records};
  ck("259 retained plus63 fresh products yield whole322",
    Object.keys(A.original_authority.product_records).length===259&&Object.keys(A.fresh_product_records).length===63&&
    Object.keys(productRecords).length===322&&same(productRecords,S.all322_product_records));
  ck("historical current295 intake259 stat epoch remains preserved",
    T.retained_modules===37&&T.retained_products===259&&T.installed_files_including_ledger===260&&
    T.compiled_only_inputs===0&&T.accepted_input_compilations===0&&T.accepted_input_replays===0&&
    T.ledger_entries_synthesized===0&&T.source_overwrites===0&&
    Object.keys(T.installed_dependency_fingerprints).length===259);
  const fingerprints=A.all322_product_fingerprints;
  ck("full322 fingerprints match before and after imported examples",
    Object.keys(fingerprints).length===322&&same(fingerprints,F.all322_product_fingerprints_before)&&
    same(fingerprints,F.all322_product_fingerprints_after));
  for(const [name,rec]of Object.entries(S.all322_product_records)){
    const fp=fingerprints[name];
    ck("full322 raw/stat byte identity "+name,fp&&fp.bytes===rec.bytes&&fp.sha256===rec.sha256&&fp.size===rec.bytes&&
      sets(Object.keys(fp),["bytes","sha256","device","inode","size","mtime_ns","ctime_ns"]));
    if(T.installed_dependency_fingerprints[name])
      ck("original259 unchanged epoch "+name,same(fp,T.installed_dependency_fingerprints[name]));
  }

  const buildPaths=module=>{
    const p=module.replaceAll(".","/"),base="lean/.lake/build/";
    return [base+"lib/lean/"+p+".olean",base+"lib/lean/"+p+".olean.hash",
      base+"lib/lean/"+p+".ilean",base+"lib/lean/"+p+".ilean.hash",
      base+"lib/lean/"+p+".trace",base+"ir/"+p+".c",base+"ir/"+p+".c.hash"];
  };
  ck("whole46 seven-product joins",S.module_product_joins.length===46&&
    new Set(S.module_product_joins.map(r=>r.module)).size===46);
  for(const r of S.module_product_joins){
    ck("exact seven product routes "+r.module,same(r.products.map(p=>p.path),buildPaths(r.module)));
    ck("exact source/object key route "+r.module,r.key===S.all46_module_keys[r.module]&&
      r.ledger_membership_required===(r.module!==S.current_ledger.foundation));
    for(const p of r.products)ck("product join identity "+p.path,byteMatch(p,S.all322_product_records[p.path]));
  }
  ck("all46 source objects remain in complete source custody",Object.keys(S.all46_source_records).length===46);
  for(const [path,record]of Object.entries(S.all46_source_records)){
    ck("complete current source route "+record.module,path==="lean/"+record.module.replaceAll(".","/")+".lean");
    ck("source hash agrees with canonical report "+record.module,CR.source_modules_sha256[record.module]===record.sha256);
    const protectedRecord=T.protected_sources.files[path];
    ck("source joins actual protected current files "+record.module,protectedRecord&&byteMatch(protectedRecord,record));
  }
  ck("only15 dependency objects materialized by standalone projection",S.standalone_projection.length===15&&
    sets(S.standalone_projection.map(r=>r.module),Q.accepted_dependencies.map(r=>r.module)));
  for(const r of S.standalone_projection){
    const expected=Q.accepted_dependencies.find(v=>v.module===r.module),node=nodes[r.module];
    ck("accepted15 exact object selected "+r.module,
      byteMatch(r.record,expected.object)&&byteMatch(r.record,S.all322_product_records[r.member])&&
      r.input_path===expected.object_input&&r.accepted_key===S.all46_module_keys[r.module]);
    ck("accepted15 exact source selected "+r.module,
      r.source_input_path===node.input_path&&r.source_member===node.canonical_path&&
      pin(S.all46_source_records[r.source_member])===node.git_blob);
  }
  ck("current raw35 member routes and caps",Object.keys(S.raw_members).length===35&&
    new Set(Object.values(S.raw_members).map(v=>v.member)).size===35&&
    Object.values(S.raw_members).every(v=>v.record.bytes<=S.limits.small_member_bytes));
  ck("current whole binding and nested originals are pinned rather than reconstructed",
    S.parent.zip_files===485&&S.parent.payload_files===484&&S.parent.binding.member==="artifact-bindings.json"&&
    S.retained_original291.member==="original/original291.zip"&&
    S.parent.binding.raw_visibility==="artifact_only_until_live_intake"&&
    S.current_ledger.body_visibility==="artifact_only_until_live_intake");
  ck("compiler schema uses current295 and explicitly differs from historical manifest",
    S.producer.compiler_schema==="p196-correlated-zero-prefix9-compiler-observation-v1"&&
    H.compiler.actual_current_schema===S.producer.compiler_schema&&
    JSON.stringify(M.compiler_observation_contract).includes("p196-corridor22-compiler-observation-v1"));
  for(const phase of ["before-acquisition","before-installation","after-native"]){
    const v=A.compiler_observations[phase],h=H.compiler.records[phase];
    ck("compiler actual receipt pin "+phase,same(v.receipt,h.receipt)&&
      same(v.receipt,S.raw_members["compiler_"+phase+"_receipt"].record));
    for(const stream of ["stdout","stderr"])
      ck("compiler raw stream route "+phase+"/"+stream,
        same(v[stream],h[stream])&&same(v[stream],S.raw_members["compiler_"+phase+"_"+stream].record));
    ck("compiler strict original observation "+phase,v.returncode===0&&v.timeout_seconds===30&&v.stdout.bytes===78);
  }
  ck("nonempty164-byte pre-acquisition stderr preserved as raw data",
    A.compiler_observations["before-acquisition"].stderr.bytes===164&&
    A.compiler_observations["before-installation"].stderr.bytes===0&&
    A.compiler_observations["after-native"].stderr.bytes===0);
  ck("all nine imported files cover10 full examples",F.results.length===9&&F.full_example_count===10&&
    F.accepted_input_compilations===0&&F.kernel_replay_invocations===0&&same(F.inputs,M.imported_audit_inputs));
  for(let n=0;n<F.results.length;n++){
    const r=F.results[n];
    ck("imported actual source/log raw routes "+n,byteMatch(r.source,S.raw_members["audit_"+n+"_source"].record)&&
      byteMatch(r.log,S.raw_members["audit_"+n+"_log"].record));
    ck("imported actual success and bounded command "+n,r.returncode===0&&r.timeout===false&&
      same(r.command,["lake","env","lean",S.producer.imported_directory+"/Audit"+n+".lean"])&&
      r.cleanup.group_absent===true&&r.cleanup.output_pipe_complete===true&&r.cleanup.parent_reaped===true);
  }
  const receiptMethod=method(Acode,"validate_current_receipts");
  for(const [alias,value]of Object.entries({s:S,c:CR,a:A,f:F,intake:T,manifest:M}))
    checkPaths("direct actual dictionary path",receiptMethod,alias,value);
  checkPaths("authority spec dictionary path",Acode,"self.spec",S);
  checkPaths("authority parent dictionary path",Acode,"self.parent",S.parent);
  checkPaths("wrapper spec dictionary path",W,"spec",S);
  checkPaths("wrapper scope dictionary path",W,"scope",Q);
  checkPaths("collector spec dictionary path",Ccode,"spec",S);
  checkPaths("collector contract dictionary path",Ccode,"contract",S.collection_contract);
  checkPaths("standalone fixed scope dictionary path",G,"self.scope",Q);
  ck("literal source control dependencies resolve",W.includes('SPEC_GIT = "'+I.selected["original295-spec.json"]+'"')&&
    W.includes('AUTHORITY_GIT = "'+I.selected["child295_intake.py"]+'"')&&
    Ccode.includes('SPEC_GIT = "'+I.selected["original295-spec.json"]+'"')&&
    Ccode.includes('WRAPPER_GIT = "'+I.selected["run_child295.py"]+'"')&&
    G.includes('SCOPE_GIT = "'+I.selected["standalone/scope.json"]+'"'));
  ck("exact two pin changes preserve every inherited native-controller byte",
    G===raw("b2144948e8a16ce4a37393a21ea4fc3558b8e50b")
      .replace("e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f",I.selected["standalone/scope.json"])
      .replace("72fd3eaab6da42082c63422c19d8267b60b2c1092bdb223719de221c81e08ae4",identity(body("standalone/scope.json")).sha256));
  const exportedGateAPIs=new Set([...G.matchAll(/^(?:    )?def ([a-zA-Z_][a-zA-Z_0-9]*)\(/gm)].map(m=>m[1]));
  const gateCalls=[...new Set([...W.matchAll(/\bgate\.([a-zA-Z_][a-zA-Z_0-9]*)\(/g)].map(m=>m[1]))];
  for(const api of gateCalls)ck("all concrete standalone gate calls resolve "+api,exportedGateAPIs.has(api));
  const utilityCalls=[...new Set([...W.matchAll(/\bg\.([a-zA-Z_][a-zA-Z_0-9]*)\(/g)].map(m=>m[1]))];
  for(const api of utilityCalls)ck("all concrete standalone utility calls resolve "+api,
    exportedGateAPIs.has(api)||G.includes("class "+api+":"));
  const carrierAPIs=new Set([...Acode.matchAll(/^    def ([a-zA-Z_][a-zA-Z_0-9]*)\(/gm)].map(m=>m[1]));
  for(const api of new Set([...W.matchAll(/\bcarrier\.([a-zA-Z_][a-zA-Z_0-9]*)\(/g)].map(m=>m[1])))
    ck("all concrete carrier API calls resolve "+api,carrierAPIs.has(api));
  for(const [name,text]of Object.entries({"standalone":G,"authority":Acode,"wrapper":W,"collector":Ccode})){
    const result=lexicalPython(text);
    ck("bounded Python string and delimiter check "+name,result.ok,result);
  }

  const ordered=(text,needles)=>{let p=-1;for(const s of needles){const next=text.indexOf(s,p+1);if(next<0)return false;p=next;}return true;};
  ck("source/runtime/compiler gates precede sole295 intake",ordered(W,[
    "retain_static_inputs(g, gate, spec, workspace)",
    "g.runtime_inventory(scope, gate.runtime, True)",
    'gate.compiler_observation("before-acquisition")',
    "carrier = a.Carrier295(g, gate, spec)","authority = carrier.prepare_authority()",
    "carrier.require_live(authority)","gate.protected_unchanged()","native = gate.run()"]));
  ck("Root binding validates actual source/run/attempt and refuses unbound authority",
    W.includes('b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"')&&
    W.includes('os.environ.get("GITHUB_SHA") == b["source_commit"]')&&
    W.includes('os.environ.get("GITHUB_RUN_ID") == str(b["run_id"])')&&
    W.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&
    W.includes('child["original295_request_budget"] == 1')&&W.includes('child["original291_request_budget"] == 0'));
  ck("inactive template retains every execution identity NULL",B.state==="UNBOUND_INACTIVE"&&
    ["source_commit","base_commit","run_id","job_id","attempt","input_root","runtime_root","input_origin",
      "whole_current_carrier_custody","root_input_review","historical_compatibility_record"].every(k=>B[k]===null)&&
    B.child295_intake.enabled===false&&B.child295_intake.authority_spec_git_blob===I.selected["original295-spec.json"]);
  ck("future immutable spec has no invented runtime authority",Object.values(S.future).every(v=>v===null));
  ck("exact runtime remains separate and must validate all4672 files",
    S.runtime_precondition.regular_file_count===4672&&
    S.runtime_precondition.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&
    S.runtime_precondition.root_must_provide_authorized_existing_compatible_runtime===true&&
    S.runtime_precondition.no_runtime_acquisition_by_this_component===true);
  ck("one1800 shared budget plus bounded300 intake no limit increase",
    S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&
    S.limits.intake_wall_seconds===300&&S.limits.virtual_memory_bytes===8*1024**3&&
    S.limits.threads===1&&S.limits.default_stack_unchanged===true&&
    W.includes("gate.started = started")&&W.includes("resource.setrlimit(resource.RLIMIT_AS"));
  ck("intake observes shared remaining budget",
    method(Acode,"remaining").includes("self.gate.remaining()")&&
    method(Acode,"remaining").includes('self.spec["limits"]["intake_wall_seconds"]'));
  ck("one request measured durably before sole endpoint call",
    ordered(method(Acode,"acquire"),['self.event("ONE_REQUEST_STARTED", archive_endpoint_request_attempts=1,',"response = self._response(token)"])&&
    (method(Acode,"acquire").match(/self\._response\(token\)/g)||[]).length===1);
  ck("response body directly enters retained unverified output before promotion",
    ordered(method(Acode,"acquire"),["os.open(self.partial","target.write(chunk)",
      'require(total == expected["bytes"] and sha.hexdigest() == expected["sha256"]',
      "self.partial.rename(self.archive)"])&&
    S.paths.partial_relative_to_evidence==="original/UNVERIFIED-original295.zip"&&
    S.paths.archive_relative_to_evidence==="original/original295.zip");
  ck("all485 outer members are authenticated before historical/raw authority",
    ordered(method(Acode,"prepare_authority"),[
      "self.acquire()","self.authenticate_all_members()","self.read_historical291()",
      "self.validate_current_receipts(historical)","self.completed = True"]));
  ck("ZIP has exact regular safe paths and no duplicate/encrypted members",
    method(Acode,"zip_index").includes("len(infos) == expected_count")&&
    method(Acode,"zip_index").includes("info.filename not in result")&&
    method(Acode,"zip_index").includes("not info.flag_bits & 1")&&
    method(Acode,"zip_index").includes("self.g.safe_relative(info.filename)"));
  ck("entire current ledger equality retains all inherited unrelated keys",
    receiptMethod.includes('ledger == {**old_ledger, **s["actual9_module_keys"]}')&&
    receiptMethod.includes('not set(old_ledger) & set(s["actual9_module_keys"])')&&
    receiptMethod.includes("foundation not in old_ledger and foundation not in ledger"));
  ck("historical stats never substitute current future stats",
    receiptMethod.includes('old_epoch == after["all259_product_fingerprints_before"]')&&
    receiptMethod.includes('== after["all259_product_fingerprints_after"]')&&
    receiptMethod.includes('a["all322_product_fingerprints"]')&&
    G.includes('self.before_context = self.context_snapshot()'));
  ck("shared live authority protects genuine current ledger before install and acceptance",
    method(Acode,"require_live").includes('authority.get("live_token") is _LIVE_AUTHORITY')&&
    method(Acode,"require_live").includes('self.spec["raw_members"]["ledger"]["input_path"]')&&
    W.includes("carrier.require_live(authority)"));
  ck("only exact local nested291 view and no old provider request",
    method(Acode,"read_historical291").includes('self.zip_index(archive, 460)')&&
    method(Acode,"read_historical291").includes("self.inner.unlink()")&&
    method(Acode,"read_historical291").includes("historical_provider_requests=0")&&
    !/https:\/\/api\.github\.com[^\n]*17933437945/.test(Acode));
  ck("compile parents created by exact source installation before compile",
    G.includes("path.parent.mkdir(parents=True, exist_ok=True)")&&
    method(G,"prepare").includes('self.context_fixed[node["context_path"]] = self.install')&&
    method(G,"stage").includes('"-o", row["context_object"], row["context_source"]')&&
    !method(G,"stage").includes('"-i"')&&I.output_parent_check.all_ten_source_object_parents_equal===true);
  ck("six new same-object replays and no infrastructure replay",
    G.includes('require(classification == "NEW_SOURCE" and module in self.objects')&&
    G.includes('self.stage(number, "replay", row, "NEW_SOURCE")')&&
    !G.includes('"replay", row, "INFRASTRUCTURE"'));
  ck("full native final integrity followed by final budget gate",
    ordered(method(G,"run"),['self.compiler_observation("after-native")',
      "self.protected_unchanged(full=True)","final_context = self.context_snapshot()",
      "self.remaining()", 'self.status = "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_ACCEPTED"']));
  ck("outer current-custody acceptance follows inherited native receipt",
    ordered(W,["native = gate.run()","gate.close_receipt(None)","carrier.close(None)",
      "payload = acceptance_payload", "gate.remaining()",'"child295-acceptance.json", payload'])&&
    W.includes('"inner_native_receipt_alone_is_not_whole_child_acceptance": True'));
  ck("all three strict compiler phases included in outer acceptance",
    W.includes('{"before-acquisition", "before-native", "after-native"}')&&
    W.includes('"current_genuine_ledger_raw_bytes_unchanged": True')&&
    W.includes('"existing46_object_recompilations": 0')&&W.includes('"existing46_object_replays": 0'));
  ck("collection counter measurement precedes archive hashing",
    ordered(Ccode,["count = None","count_known = False",
      'evidence / "acquisition-accounting.original.json"',"count = measured","count_known = True",
      "for path in candidates:","rec = record_file(path, maximum)"])&&
    Ccode.includes("type(measured) is int and measured in (0, 1)"));
  ck("failed or incomplete bytes remain in the artifact with honest labels",
    Ccode.includes('"UNVERIFIED_DIAGNOSTIC_BYTES"')&&
    Ccode.includes('"identity_claimed": False')&&Ccode.includes('"fallback_archive_copy_attempted": False')&&
    !Ccode.includes("shutil.copy")&&!Ccode.includes("urllib")&&!Ccode.includes("subprocess"));
  ck("collector raw current ledger copy is exact bytes and never reconstructed",
    Ccode.includes('require(identity(raw) == ledger["record"]')&&
    Ccode.includes("new_bytes(destination, raw)")&&
    Ccode.includes('"current_parent_ledger_bytes": 16516'));
  ck("collector preserves code plus complete input authority and binary native logs",
    Ccode.includes('("standalone/standalone_gate.py",')&&
    Ccode.includes('("child295_intake.py",')&&Ccode.includes("os.walk(work, followlinks=False)")&&
    Ccode.includes('"evidence/original295-input-authority.json"'));
  ck("bounded canonical base64 exports actual preserved raw receipts",
    Ccode.includes('base64.b64encode(chunk).decode("ascii")')&&
    Ccode.includes('require(identity(raw) == rec')&&Ccode.includes('"json_reserialization_of_raw_receipts": False')&&
    S.collection_contract.raw_export_file_bytes===8*1024**2&&
    S.collection_contract.raw_export_total_bytes===16*1024**2&&
    S.collection_contract.raw_export_chunk_bytes===49152);
  ck("collector never creates native acceptance",Ccode.includes('"native_acceptance_claimed_by_collector": False')&&
    Ccode.includes('"native_processes_by_collector": 0')&&Ccode.includes('"provider_requests_by_collector": 0')&&
    S.collection_contract.new_native_acceptance_claimed_by_collector===false);
  ck("native and collector ownership remain bounded",S.collection_contract.wall_seconds===300&&
    S.collection_contract.max_regular_files===512&&S.collection_contract.max_total_bytes===8*1024**3&&
    W.includes('signal.signal(sig, signal.SIG_IGN)')&&
    G.includes("os.killpg"));
  const HF=JSON.parse(JSON.stringify(I.historical_standalone.fixture));
  HF.inverse.source_pool=Object.fromEntries(I.historical_standalone.source_pool_keys.map(k=>[k,raw(k)]));
  const oldVerify=new Function(raw(pin(I.historical_standalone.verifier))+";return verifyOriginal18StandaloneSource;")();
  const oldResult=oldVerify(HF);
  const expectedOld=JSON.parse(raw(pin(I.historical_standalone.result)));
  ck("historical standalone author1049 reproduced once without changing its old f2 source",
    oldResult.failed===0&&oldResult.passed===1049&&same(oldResult,expectedOld));
  ck("historical author output reproduces exact published bytes",
    JSON.stringify(oldResult,null,2)+"\n"===raw(pin(I.historical_standalone.result)));
  const q=I.execution_qualifications;
  ck("source-only action boundary is explicit",
    q.native_execution===false&&q.python_execution===false&&q.python_AST_execution===false&&
    q.controller_execution===false&&q.original_provider_log_archive_acquisition===false&&q.refs_or_activation===false);
  ck("unheld raw current bodies and local runtime are not fabricated",
    q.current295_binding_body_held===false&&q.current295_after_body_held===false&&
    q.current295_ledger_body_held===false&&q.current295_binary_products_held===false&&
    q.exact_runtime_manifest_body_held===false&&q.exact_runtime_materialization_bound===false);
  return {
    schema:"p196-original18-child295-source-author-checks-v1",
    status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_RUNTIME_UNBOUND":"FAILED_SOURCE_CHECKS",
    passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,
    selected_controls:I.selected,
    counts:{whole_files:30,inverse_stages:stageCount,inverse_positions:positionCount,unchanged_static_inputs:unchanged,
      source_nodes:25,source_edges:edges,new_modules:6,new_endpoints:8,new_arguments:110,
      infrastructure_modules:4,infrastructure_interfaces:39,infrastructure_arguments:199,
      whole_parent_descriptors:46,whole_parent_products:322,whole_current_ledger_bytes:16516,
      existing_objects_used:15,whole_parent_acquisitions_authorized:1,old_original_acquisitions:0,
      raw295_receipts_held:4,bound295_manifest_held:1,historical_author_checks:oldResult.passed},
    endpoint_inventory:endpointRows,
    native_execution:false,python_or_AST_execution:false,provider_acquisition:false,ref_or_activation:false,
    exact_runtime_materialization_bound:false,complete_current_run_binding_bound:false,
    inherited_author_reproduction:{verifier:I.historical_standalone.verifier,result:I.historical_standalone.result,checks:oldResult.passed,exact:true},
    checks
  };
}
