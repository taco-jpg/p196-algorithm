function firstBitReview(raw, cfg, H) {
  const js=x=>JSON.stringify(x,null,2)+"\n", parse=k=>JSON.parse(raw[k]);
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEqual=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
  const checks=[];let section="inputs";
  const add=(label,pass,details)=>{const r={id:checks.length+1,section,label,pass:!!pass};if(details!==undefined)r.details=details;checks.push(r);};
  const checkPin=(label,text,pin)=>add(label,typeof text==="string"&&pinEqual(H(text),pin));
  const source=raw.source, C=parse("source_contract"), A=parse("author_intake"), AI=parse("author_index");
  const N=parse("native_gate"), RI=parse("recovery_index"), I=parse("recovery_intake"), S=parse("recovery_seal");
  const CL=parse("minimal_closure"), PC=parse("physical_closure"), NC=parse("native_contract"), OLD=parse("historical_gate");
  const HIST=parse("complete_history"), AR=parse("author_reproduction"), RR=parse("recovery_reproduction");
  const P=parse("recovery_plan"), TR=parse("transport_result"), PH=parse("physical_readback");
  const pins=Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,H(v)]));
  for(const [role,value] of Object.entries(raw))add("whole raw input retained: "+role,typeof value==="string"&&value.length>=0);
  checkPin("source exact expected current identity",source,cfg.expected.source);
  add("source contract author and current identity",C.author===cfg.author&&pinEqual(C.current_source,cfg.expected.source));
  add("whole source returned by contract",C.complete_source===source);
  add("author source and raw object identities",pinEqual(A.source,cfg.expected.source)&&pinEqual(A.object,cfg.expected.object));
  for(const k of ["source_contract","native_contract","complete_history","reproduction"]) {
    const role=k==="reproduction"?"author_reproduction":k;
    checkPin("original author intake pin: "+k,raw[role],A[k]);
  }
  checkPin("original author index pin",raw.author_index,A.complete_index);
  checkPin("recovery intake pin",raw.recovery_intake,RI.intake);
  checkPin("recovery seal pin",raw.recovery_seal,RI.seal);
  checkPin("recovery gate pin",raw.native_gate,RI.native_evidence["result.json"]);
  checkPin("minimal closure pin",raw.minimal_closure,RI.minimal_closure);
  checkPin("physical closure pin",raw.physical_closure,RI.physical_parent_closure);
  checkPin("recovery replay receipt",raw.recovery_reproduction,RI.reproduction);
  checkPin("recovery driver pin",raw.recovery_driver,RI.native_gate_driver);
  checkPin("recovery plan pin",raw.recovery_plan,RI.native_gate_plan);
  checkPin("historical gate pin",raw.historical_gate,RI.historical_gate);
  checkPin("fresh transport closed receipt pin",raw.transport_result,RI.fresh_transport["result.json"]);
  checkPin("closed parent intake pin",raw.parent_intake,C.closed_parent_intake);
  checkPin("closed parent native gate pin",raw.parent_native_gate,C.closed_parent_native_gate);
  checkPin("closed public obstruction gate pin",raw.donor_native_gate,C.existing_head_one_obstruction_gate);

  section="current source and exact defining API";
  const matches=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)\b/gm)];
  const prints=[...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const publicNames=matches.filter(m=>!m[1]).map(m=>cfg.namespace+"."+m[2]);
  add("current module and namespace",C.module===cfg.module&&C.namespace===cfg.namespace&&source.includes("namespace "+cfg.namespace+"\n"));
  add("ten complete declarations and eight public endpoints",matches.length===10&&publicNames.length===8&&C.complete_declarations.length===10);
  add("exact public print order",equal(prints.map(n=>cfg.namespace+"."+n),publicNames)&&equal(publicNames,C.public_endpoints));
  add("safe proof source has no bypass declarations",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b/m.test(source));
  add("strict source options retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"));
  const declMap=new Map(C.complete_declarations.map(d=>[d.name,d]));
  function spanCheck(prefix,d,text,pin) {
    checkPin(prefix+": defining source",text,pin);
    add(prefix+": source identity",pinEqual(d.source,pin));
    add(prefix+": complete character range",Number.isInteger(d.start)&&Number.isInteger(d.end)&&d.start>=0&&d.end>d.start&&d.end<=text.length&&text.slice(d.start,d.end)===d.body);
    checkPin(prefix+": complete UTF8 body identity",d.body,d.span_pin);
    add(prefix+": starts at declared name",new RegExp("^(?:private\\s+)?(?:protected\\s+)?(?:noncomputable\\s+)?"+d.kind+"\\s+"+d.name.replaceAll(".","\\.")+"\\b").test(d.body));
    add(prefix+": header prefix retained",d.body.startsWith(d.header));
    if(d.kind==="theorem") {
      const isPinnedCoreTermProof=d.module==="Init.Data.Nat.Div.Basic"&&d.name==="mod_eq_of_lt";
      const proofStart=isPinnedCoreTermProof?d.body.indexOf(":="):d.body.search(/:=\s*by\b/);
      add(prefix+": proof-delimiter-aware full header",proofStart>=0&&d.body.slice(0,proofStart)===d.header);
      add(prefix+": whole proof retained",proofStart>=0&&d.body.slice(proofStart+2).trim()===d.proof);
    }
    add(prefix+": exact start line",text.slice(0,d.start).split("\n").length===d.line_start);
    add(prefix+": exact final line",text.slice(0,d.end).split("\n").length-1===d.line_end);
  }
  for(let i=0;i<matches.length;i++) {
    const d=C.complete_declarations[i],m=matches[i];
    add("current declaration order: "+d.name,d.name===m[2]&&d.start===m.index&&d.visibility===(m[1]?"private":"public"));
    spanCheck("current:"+d.name,d,source,C.current_source);
  }
  add("complete defining document count",C.complete_defining_documents.length===cfg.expected.defining_documents);
  const documentMap=new Map(C.complete_defining_documents.map(d=>[d.module,d]));
  add("defining module names unique",documentMap.size===21);
  let selectedCount=0;
  const documentQualifications=[];
  const closureMap=new Map(CL.rows.map(r=>[r.module,r]));
  for(const d of C.complete_defining_documents) {
    checkPin("whole defining document: "+d.module,d.complete_source,d.source);
    const r=closureMap.get(d.module);
    if(r) {
      add("defining document source joins actual execution closure: "+d.module,pinEqual(r.source,d.source));
      const imports=[...d.complete_source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
      add("defining document imports join closure: "+d.module,equal(imports,r.imports));
      documentQualifications.push({module:d.module,source:d.source,scope:"ACTUAL_EXECUTION_CLOSURE_SOURCE",selected_interfaces:d.selected.length});
    } else {
      add("supplemental document is explicit Std definition",d.module==="Init.Data.Nat.Div.Basic");
      documentQualifications.push({module:d.module,source:d.source,scope:"SUPPLEMENTAL_PINNED_STANDARD_DEFINITION_NOT_A_PROJECT_OBJECT",selected_interfaces:d.selected.length});
    }
    for(const s of d.selected){selectedCount++;add("selected interface belongs to defining module: "+s.name,s.module===d.module);spanCheck("selected:"+d.module+"."+s.name,s,d.complete_source,d.source);}
  }
  add("all twenty-nine selected interfaces counted",selectedCount===29&&selectedCount===C.selected_interface_count);
  const executable=d=>d.body.split("\n-- Exact compiled utility:")[0].trimEnd();
  const copyQualifications=[];
  for(const copy of C.exact_private_copies) {
    const d=declMap.get(copy.current.name), donor=documentMap.get(copy.donor.module);
    add("private copy current whole record: "+d.name,equal(copy.current,d));
    add("private copy donor whole span: "+d.name,donor.complete_source.slice(copy.donor.start,copy.donor.end)===copy.donor.body&&pinEqual(H(copy.donor.body),copy.donor.span_pin));
    add("private copy executable theorem bytes: "+d.name,executable(copy.current)===executable(copy.donor));
    copyQualifications.push({name:d.name,current_complete_span:d.span_pin,donor_complete_span:copy.donor.span_pin,executable_span:H(executable(d)),exact_executable_copy:true,qualification:"Only the separately preserved trailing donor attribution comment lies outside the compared executable theorem span."});
  }
  add("both private copies covered",copyQualifications.length===2);
  const parentDoc=documentMap.get("P196.Actual196TwoFourteenPZeroAOneNext");
  const nextHistory=parentDoc.selected.find(d=>d.name==="pzero_aone_further_history");
  const ports=parentDoc.selected.find(d=>d.name==="SixteenAOneNextPorts");
  add("same original history record retained exactly",equal(C.same_history_input,nextHistory));
  add("current endpoint complete record retained exactly",equal(C.exact_current_endpoint,declMap.get("actual_pzero_next_first_bit_one")));
  add("all original same-row port components retained in dependency",["DecimalDigits.carry q K = 1","DecimalDigits.carry q (K-4) = n","wordPrefix q 4","x = lowDigit w l","(AOneNGThird p z b j = 4+4*p → l ≤ a)"].every(x=>ports.body.includes(x)));
  add("final theorem preserves supplied row and conditional p/j premise",["(hd : Canonical (orbit 196 t) d K)","(hp0 : p = 0)","(hpj : p = 0 → j = 1)","(hports : SixteenAOneNextPorts (columnSum d K) K p z b j a l m n x w)"].every(x=>C.exact_current_endpoint.body.includes(x)));
  add("final theorem concludes only the first-bit equality",C.exact_current_endpoint.header.trimEnd().endsWith("a = 1"));

  section="complete source history";
  add("two complete deltas and four directions",HIST.complete_deltas.length===2&&HIST.complete_directions.length===4);
  checkPin("original whole source identity",HIST.complete_deltas[0].full_before,HIST.original_source);
  checkPin("intermediate whole source identity",HIST.complete_deltas[0].full_after,HIST.intermediate_source);
  checkPin("current whole source identity",HIST.complete_deltas[1].full_after,HIST.current_source);
  add("whole chain links and ends at current source",HIST.complete_deltas[0].full_after===HIST.complete_deltas[1].full_before&&HIST.complete_deltas[1].full_after===source);
  const deltaDirections=[];
  for(let n=0;n<HIST.complete_deltas.length;n++) {
    const d=HIST.complete_deltas[n];let forward=d.full_before;
    checkPin("delta before whole pin "+n,d.full_before,d.original);
    checkPin("delta after whole pin "+n,d.full_after,d.current);
    for(const [i,e] of d.edits.entries()){
      add("unique forward replacement "+n+"/"+i,forward.split(e.old).length===2);
      forward=forward.replace(e.old,e.next);
    }
    let reverse=d.full_after;
    for(const [i,e] of [...d.edits].reverse().entries()){
      add("unique reverse replacement "+n+"/"+i,reverse.split(e.next).length===2);
      reverse=reverse.replace(e.next,e.old);
    }
    add("whole forward bytes exact "+n,forward===d.full_after);
    add("whole reverse bytes exact "+n,reverse===d.full_before);
    const hf=HIST.complete_directions.find(x=>x.label==="forward"+n),hr=HIST.complete_directions.find(x=>x.label==="reverse"+n);
    add("published complete direction text retained "+n,hf.text===forward&&hr.text===reverse&&pinEqual(H(forward),hf.pin)&&pinEqual(H(reverse),hr.pin));
    const headList=t=>[...t.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>{const end=t.indexOf(":= by",m.index);return t.slice(m.index,end).replace(/\(_hl : l < 2\)/g,"(hl : l < 2)");});
    add("all ten propositions unchanged modulo two binder alpha names "+n,equal(headList(d.full_before),headList(d.full_after)));
    add("all eight endpoint print lines unchanged "+n,equal(d.full_before.match(/^#print axioms .+$/gm),d.full_after.match(/^#print axioms .+$/gm)));
    const fail=HIST.complete_failed_attempts[n];
    add("preserved original failure status "+n,fail.receipt.exit_code!==0&&fail.receipt.status==="STRICT_FAILED"&&fail.receipt.official_replay_performed===false&&fail.receipt.imported_endpoint_audit_performed===false);
    checkPin("preserved entire failed log "+n,fail.complete_log,d.failed_log);
    add("preserved failed source identity "+n,pinEqual(fail.receipt.source,d.original)&&pinEqual(fail.receipt.log,d.failed_log));
    deltaDirections.push({label:"forward"+n,pin:H(forward),text:forward},{label:"reverse"+n,pin:H(reverse),text:reverse});
  }
  add("first repair exact three edits",HIST.complete_deltas[0].edits.length===3);
  add("final repair exact one alpha edit",HIST.complete_deltas[1].edits.length===1&&HIST.complete_deltas[1].proof_bodies_unchanged===true);
  add("closed original author reproduction retained",AR.status==="PASS"&&AR.counts.inputs===24&&AR.counts.whole_outputs===5&&AR.counts.directions===4&&AR.counts.checks===35&&AR.counts.failed===0&&AR.checks.every(c=>c.passed===true));
  for(const role of ["source_contract","native_contract","complete_history"])checkPin("closed author whole output joined: "+role,raw[role],AR.output_pins[role]);
  add("closed author proof/reproduction boundaries retained",AR.native_proof_invocations===0&&AR.old_reproductions_repeated===0);

  section="minimal import closure and exact previous objects";
  const rowNames=CL.rows.map(r=>r.module),topoIndex=new Map(CL.topological_order.map((n,i)=>[n,i]));
  const oldRows=NC.complete_replay_manifest.parent_objects.complete_readonly_dependency_objects;
  const oldMap=new Map(oldRows.map(r=>[r.module,r]));
  const physicalMap=new Map(PC.rows.map(r=>[r.module,r]));
  add("126 unique current closure nodes",CL.root===cfg.module&&CL.rows.length===126&&new Set(rowNames).size===126);
  add("complete topological order is exact row sequence",equal(rowNames,CL.topological_order)&&topoIndex.size===126);
  add("old 128-parent map retained",oldRows.length===128&&oldMap.size===128&&NC.complete_replay_manifest.base_count===128);
  add("current 125-parent physical map retained",PC.rows.length===125&&physicalMap.size===125&&N.parent_object_count===125&&Object.keys(N.parent_objects).length===125);
  add("all 126 exact source snapshots retained",Object.keys(N.sources).length===126);
  add("closure carries no missing source or hash mismatch",CL.missing_import_sources.length===0&&CL.original_parent_hash_mismatches.length===0);
  const derivedProject=[],derivedStandard=[];
  for(const r of CL.rows) {
    const suffix="/"+r.module.replaceAll(".","/");
    const sourceEntries=Object.entries(N.sources).filter(([p])=>p.endsWith(suffix+".lean"));
    add("exact native source snapshot: "+r.module,sourceEntries.length===1&&pinEqual(sourceEntries[0][1],r.source));
    add("complete source/object identities: "+r.module,[r.source,r.object].every(p=>/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes)&&p.bytes>0));
    if(r.module!==cfg.module) {
      const previous=oldMap.get(r.module),physical=physicalMap.get(r.module);
      const objEntries=Object.entries(N.parent_objects).filter(([p])=>p.endsWith(suffix+".olean"));
      add("unchanged historical object: "+r.module,!!previous&&pinEqual(previous.identity,r.object));
      add("same executed native object: "+r.module,objEntries.length===1&&pinEqual(objEntries[0][1],r.object));
      add("physical prior source/object identity: "+r.module,!!physical&&pinEqual(physical.source.identity,r.source)&&pinEqual(physical.object.identity,r.object));
      add("physical exact imports: "+r.module,!!physical&&equal(physical.imports,r.imports));
      add("prior source/object regular readonly single-link: "+r.module,!!physical&&[physical.source,physical.object].every(p=>p.regular&&p.readonly&&p.single_link));
    } else {
      add("target whole source/object identities",pinEqual(r.source,cfg.expected.source)&&pinEqual(r.object,cfg.expected.object));
      const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
      add("two direct imports exact across source and gate",equal(r.imports,imports)&&equal(imports,N.imports)&&imports.length===2);
    }
    add("no duplicate import per module: "+r.module,new Set(r.imports).size===r.imports.length);
    for(const imp of r.imports) {
      if(imp.startsWith("P196.")){derivedProject.push([r.module,imp]);add("complete ordered project edge "+r.module+" -> "+imp,closureMap.has(imp)&&topoIndex.get(imp)<topoIndex.get(r.module));}
      else {derivedStandard.push([r.module,imp]);add("only pinned standard dependency "+r.module,imp==="Std");}
    }
  }
  const sorted=x=>x.map(e=>e.join("\0")).sort();
  add("all 194 project edges derived exactly",derivedProject.length===194&&equal(sorted(derivedProject),sorted(CL.project_edges))&&equal(CL.project_edges,PC.project_edges));
  add("all three Std edges derived exactly",derivedStandard.length===3&&equal(sorted(derivedStandard),sorted(CL.standard_edges))&&equal(CL.standard_edges,PC.standard_edges));
  const omitted=oldRows.map(r=>r.module).filter(n=>!closureMap.has(n));
  add("three original nondependencies explicitly omitted",omitted.length===3&&equal([...omitted].sort(),[...CL.omitted_original_modules].sort())&&equal(CL.omitted_original_modules,PC.omitted_original_modules));
  add("historical preparation target-lost field preserved",PC.target.current_object_status==="LOST_AWAITING_AUTHORIZED_RECOVERY_ONLY_REBUILD");
  add("no accepted parent proof invocation in materialization",PC.counts.parent_proof_invocations===0&&PC.counts.new_object_encodings===0&&PC.counts.source_decodes===0);

  section="closed native gates and recovery qualification";
  add("closed historical native gate remains exact",equal(NC.complete_gate,OLD)&&OLD.status==="PASSED"&&OLD.completed===1&&OLD.audited_public_theorems===8&&OLD.input_objects_unchanged===true);
  const oldTarget=OLD.targets.find(t=>t.module===cfg.module);
  add("old native pair exactly matches current pair",!!oldTarget&&pinEqual(oldTarget.source_pin,cfg.expected.source)&&pinEqual(oldTarget.object_pin,cfg.expected.object));
  add("old successful strict receipt is bound",NC.complete_strict_receipt.exit_code===0&&!NC.complete_strict_receipt.wall_timeout&&pinEqual(NC.complete_strict_receipt.source,cfg.expected.source)&&pinEqual(NC.complete_strict_receipt.object,cfg.expected.object));
  add("old gate selected endpoints are current ordered endpoints",equal(oldTarget.selected_endpoints,publicNames)&&equal(oldTarget.audited_public_theorems,publicNames));
  add("current recovery-only native status is exact",N.status==="RECOVERY_ONLY_STRICT_REPLAY_IMPORTED8_PASS"&&N.purpose==="RECOVERY_ONLY_REBUILD_EXACT_SOURCE_NO_NEW_MATHEMATICAL_CREDIT");
  add("current recovered pair matches original raw identities",pinEqual(N.source,cfg.expected.source)&&pinEqual(N.object,cfg.expected.object)&&pinEqual(N.historical_object,cfg.expected.object)&&N.historical_object_identity_matches===true);
  add("current three closed stages recorded once",N.stages.length===3&&N.recovery_strict_invocations===1&&N.target_replay_invocations===1&&N.target_imported_audit_invocations===1);
  add("no accepted parents rebuilt or new mathematics claimed by recovery",N.parent_proof_invocations===0&&N.new_mathematical_credit===false&&N.new_admission_claimed===false);
  add("same recovered object and all input/source records unchanged",N.same_object_replay_and_audit&&N.all_parent_objects_unchanged&&N.all_source_texts_unchanged&&N.recovered_object_readonly_independent);
  add("current recovery plan has exact source/object and closure",pinEqual(P.source,cfg.expected.source)&&pinEqual(P.historical_object,cfg.expected.object)&&pinEqual(P.expected_parent_closure,pins.minimal_closure)&&P.required_parent_count===125);
  add("current plan and driver bind native gate",pinEqual(N.plan,pins.recovery_plan)&&pinEqual(N.driver,pins.recovery_driver));
  add("same pinned compiler and official checker retained",equal(N.compiler,OLD.compiler)&&equal(N.checker,OLD.checker)&&equal(N.compiler,P.compiler)&&equal(N.checker,P.checker));
  add("same explicit limits and axiom allowlist",equal(N.limits,P.strict_limits)&&equal(N.allowed_axioms,cfg.allowed_axioms)&&N.limits.threads===1);
  const receipts=[parse("strict_receipt"),parse("replay_receipt"),parse("audit_receipt")];
  for(let i=0;i<3;i++){
    const st=N.stages[i],receipt=receipts[i];
    add("whole completed stage receipt "+st.name,equal(st,receipt));
    add("stage passed without timeout "+st.name,st.status==="passed"&&st.exit_code===0&&st.wall_timeout===false);
    add("stage remains on exact isolated library "+st.name,st.LEAN_PATH===PC.current_library&&st.LEAN_NUM_THREADS==="1"&&equal(st.limits,N.limits));
    if(i===0||i===2){checkPin("full strict/imported log "+st.name,raw.strict_log,st.log_pin);add("warnings remain errors "+st.name,st.command.includes("-DwarningAsError=true")&&st.command.includes("-j1"));}
    else add("official checker exact module and empty success log",equal(st.command,[N.checker.path,cfg.module])&&pinEqual(st.log_pin,H("")));
  }
  const parsedAxioms={};
  for(const m of raw.strict_log.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)){
    add("unique printed endpoint "+m[1],!Object.prototype.hasOwnProperty.call(parsedAxioms,m[1]));
    parsedAxioms[m[1]]=(m[2]||"").split(",").map(x=>x.trim()).filter(Boolean);
  }
  add("exact strict/imported endpoint order",equal(Object.keys(parsedAxioms),publicNames));
  add("exact same strict/imported whole axiom maps",equal(parsedAxioms,N.strict_axioms)&&equal(parsedAxioms,N.imported_axioms)&&equal(parsedAxioms,oldTarget.strict_axioms)&&equal(parsedAxioms,oldTarget.imported_axioms));
  for(const [name,axioms] of Object.entries(parsedAxioms))add("allowed unique axioms "+name,new Set(axioms).size===axioms.length&&axioms.every(x=>cfg.allowed_axioms.includes(x)));
  add("full imported audit source is exactly generated endpoint list",raw.audit_source==="import "+cfg.module+"\n"+publicNames.map(n=>"#print axioms "+n+"\n").join(""));
  const driver=raw.recovery_driver;
  const driverClauses=[
    "assert __debug__ and not RUN.exists()",
    'assert pin((ROOT/"recovery/minimal-closure.json").read_bytes())==PLAN["expected_parent_closure"]',
    "assert path.is_file() and not path.is_symlink()",
    "assert info.st_nlink==1",
    "assert stat.S_IMODE(info.st_mode)==0o444",
    'assert set(str(p) for p in LIB.rglob("*.olean"))==set(snapshot)',
    'assert selected==endpoints and len(endpoints)==8',
    'assert len(value)==len(set(value)) and set(value)<=set(PLAN[\'allowed_axioms\'])',
    'assert imported==strict_axioms',
    'for p,h in snapshot.items():checked_file(Path(p),h)',
    'for p,h in source_snapshot.items():checked_file(Path(p),h)',
    'checked_file(obj,op)'
  ];
  for(const clause of driverClauses)add("reviewed native driver guard: "+clause,driver.includes(clause));
  add("driver records historical equality without inventing it",'state["historical_object_identity_matches"]=op==PLAN["historical_object"]'===driver.match(/state\["historical_object_identity_matches"\]=[^\n]+/)?.[0]);
  add("closed recovery seal binds exact pair and gate",pinEqual(S.source,cfg.expected.source)&&pinEqual(S.object,cfg.expected.object)&&pinEqual(S.fresh_native_gate,pins.native_gate)&&pinEqual(S.historical_native_gate,pins.historical_gate));
  add("recovery-only counts and original lost encoding retained",S.historical_packet_status==="LOST_NOT_REPRODUCED"&&S.counts.new_mathematical_results===0&&S.counts.parent_proof_invocations===0&&S.counts.fresh_encodings===1);
  add("full closed recovery reproduction reused without execution",RR.status==="EXACT"&&RR.complete_input_count===10&&RR.counts.checks===12&&RR.counts.failed===0&&RR.whole_outputs.length===2&&RR.whole_outputs.every(x=>x.pass&&pinEqual(x.expected,x.observed))&&RR.codecs_invoked===0&&RR.proof_invocations===0);
  add("recovery reproduction seal output exact",RR.whole_outputs.some(x=>x.name==="seal"&&pinEqual(x.expected,pins.recovery_seal)));
  add("fresh transport is separate exact current packet",pinEqual(TR.packet,S.fresh_transport)&&pinEqual(TR.packet,RI.fresh_transport.packet)&&!pinEqual(TR.packet,RI.historical_packet_identity));
  add("fresh transport refers to current pair and recovery gate",pinEqual(TR.source,cfg.expected.source)&&pinEqual(TR.raw_object,cfg.expected.object)&&pinEqual(TR.recovery_gate,pins.native_gate));
  add("fresh once-only encoding boundary remains closed",TR.status==="ENCODED_ONCE_FRESH_RECOVERED_OBJECT"&&TR.counts.zlib_calls===1&&TR.counts.base64_calls===1&&TR.counts.decodes===0&&TR.further_encoding_for_this_window_forbidden===true&&TR.historical_packet_status==="LOST_NOT_REPRODUCED");
  const parentGate=parse("parent_native_gate"),parentTarget=parentGate.targets.find(t=>t.module===N.imports[0]),donorGate=parse("donor_native_gate");
  add("first direct parent closed exact pair reused",parentGate.status==="PASSED"&&parentTarget.status==="PASSED"&&pinEqual(parentTarget.source_pin,closureMap.get(N.imports[0]).source)&&pinEqual(parentTarget.object_pin,closureMap.get(N.imports[0]).object));
  add("public obstruction closed exact pair reused",donorGate.status==="PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT"&&pinEqual(donorGate.source,closureMap.get(N.imports[1]).source)&&pinEqual(donorGate.object,closureMap.get(N.imports[1]).object)&&donorGate.endpoints.includes("Actual196FourteenSourceEighteenOneGrowingContinuation.actual_one_zero_small_impossible"));
  add("original requested reviewer and pending labels unchanged",A.requested_independent_reviewer==="/root"&&A.actual_independent_source_reviewer===null&&A.independent_source_review_pending===true&&C.independent_source_peer===null);
  add("original broader metadata and canonical gates remain explicit",A.full_inherited_api_and_closure_pending===true&&A.canonical_adoption_separate===true&&C.canonical_adoption_separate===true);

  section="bounded current physical observation";
  add("current physical check passed",PH.status==="PASS"&&PH.records.length===6&&PH.counts.proof_invocations===0&&PH.counts.object_decodes===0&&PH.counts.object_encodings===0);
  checkPin("physical reader full source pin",raw.physical_driver,PH.driver);
  checkPin("physical reader complete plan pin",raw.physical_plan,PH.plan);
  for(const r of PH.records){add("fresh exact file identity "+r.role,r.pass&&pinEqual(r.expected,r.observed));add("fresh regular readonly independent file "+r.role,r.regular&&!r.symlink&&r.readonly&&r.single_link);}
  add("fresh current source and raw object match",pinEqual(PH.records.find(r=>r.role==="current_source").observed,cfg.expected.source)&&pinEqual(PH.records.find(r=>r.role==="current_raw_object").observed,cfg.expected.object));
  section="review disposition bindings";
  for(const m of cfg.mathematical_dispositions)add("complete independent disposition bound to declaration: "+m.declaration,declMap.has(m.declaration)&&m.visibility===declMap.get(m.declaration).visibility&&m.status.startsWith("PASS")&&m.assessment.length>100);
  add("all eight current public proofs and two private utilities assessed",cfg.mathematical_dispositions.length===10&&cfg.mathematical_dispositions.filter(x=>x.visibility==="public").length===8);
  const failed=checks.filter(x=>!x.pass);
  const dataCount=checks.length,total=dataCount+cfg.mathematical_dispositions.length+cfg.scope.length;
  const status=failed.length?"FAIL":"COMPLETE_INDEPENDENT_CURRENT_SOURCE_CONTRACT_NATIVE_BINDING_PASS";
  const audit={schema:"p196.orbit.FirstBit.complete-independent-audit.v1",reviewer:cfg.reviewer,status,source:cfg.expected.source,counts:{DATA:dataCount,mathematical_dispositions:10,public_endpoint_dispositions:8,scope:cfg.scope.length,total,failed:failed.length},checks,candidate_findings:failed.map(x=>({id:x.id,label:x.label})),candidate_changes:[]};
  const bindings={schema:"p196.orbit.FirstBit.complete-current-peer-bindings.v1",reviewer:cfg.reviewer,status,source:cfg.expected.source,raw_object:cfg.expected.object,complete_original_source_contract:C,complete_current_import_closure:CL,complete_current_native_gate:N,exact_current_endpoint:C.exact_current_endpoint,complete_original_same_history_input:C.same_history_input,complete_original_port_record:ports,complete_mathematical_dispositions:cfg.mathematical_dispositions.map(m=>({...m,complete_declaration:declMap.get(m.declaration)})),complete_document_scope:documentQualifications,complete_private_copy_qualifications:copyQualifications,complete_current_recovery_seal:S,original_reviewer_labels:{requested:A.requested_independent_reviewer,actual_at_creation:A.actual_independent_source_reviewer,source_review_pending_at_creation:A.independent_source_review_pending,broader_inherited_metadata_pending_at_creation:A.full_inherited_api_and_closure_pending},actual_current_reviewer:cfg.reviewer,canonical_adoption_separate:true,whole_parent_proof_reviews_reused:true,complete_scope:cfg.scope,input_pins:pins};
  const history={schema:"p196.orbit.FirstBit.complete-preserved-history-and-recovery-qualification.v1",reviewer:cfg.reviewer,status,complete_original_source_history:HIST,independently_reconstructed_four_directions:deltaDirections,complete_original_native_gate:OLD,complete_physical_parent_closure_at_preparation:PC,complete_current_recovery_seal:S,complete_fresh_transport_receipt:TR,closed_original_author_reproduction:AR,closed_recovery_reproduction:RR,reviewer_preparation:parse("reviewer_preparation"),candidate_findings:[],candidate_changes:[],qualification:"The physical preparation target-lost label remains exact history. The current recovered native pair and fresh closed encoding are joined additively. Lost original encoding is not recreated or relabelled; no old proof or author reproduction was executed by this review."};
  const texts={audit:js(audit),bindings:js(bindings),history:js(history)};
  const review={schema:"p196.orbit.FirstBit.complete-independent-current-source-review.v1",reviewer:cfg.reviewer,author:cfg.author,status,counts:audit.counts,module:cfg.module,current_source:cfg.expected.source,current_raw_object:cfg.expected.object,complete_current_source_and_contract:pins.source_contract,complete_current_import_closure:pins.minimal_closure,current_recovery_native_gate:pins.native_gate,closed_original_native_gate:pins.historical_gate,current_recovery_intake:pins.recovery_intake,current_recovery_index:pins.recovery_index,current_fresh_object_transport:TR.packet,historical_object_transport_status:"LOST_NOT_REPRODUCED",complete_independent_audit:H(texts.audit),complete_current_bindings:H(texts.bindings),complete_preserved_history:H(texts.history),bounded_physical_readback:pins.physical_readback,complete_mathematical_dispositions:cfg.mathematical_dispositions,exact_public_endpoint:C.exact_current_endpoint,scope:cfg.scope,candidate_findings:audit.candidate_findings,candidate_changes:[],new_proof_invocations:0,object_decodes:0,object_encodings:0,accepted_parent_rebuilds:0,closed_author_reproductions_repeated:0,canonical_adoption_separate:true,original_requested_reviewer_label_preserved:true,actual_current_reviewer:cfg.reviewer};
  texts.review=js(review);
  return texts;
}
