function correlationPeerReview(raw,cfg,H) {
  const J=x=>JSON.stringify(x,null,2)+"\n",P=k=>JSON.parse(raw[k]);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pe=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
  const checks=[];let section="whole input identities";
  const add=(label,pass,details)=>{const r={id:checks.length+1,section,label,pass:!!pass};if(details!==undefined)r.details=details;checks.push(r);};
  const cp=(label,t,p)=>add(label,typeof t==="string"&&pe(H(t),p));
  const C=P("contract"), HIST=P("history"),NB=P("native_bindings"),D=P("contract_delta"),I=P("intake"),IX=P("index"),CL=P("current_closure"),N=P("native_gate"),S=P("scope"),AR=P("author_reproduction"),AH=P("author_helpers");
  const PR=P("parent_review"),PI=P("parent_intake"),PIX=P("parent_index"),PC=P("parent_closure"),PN=P("parent_native_gate"),PS=P("parent_recovery_seal"),PH=P("physical_readback"),PP=P("physical_plan");
  const source=raw.source,pins=Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,H(v)]));
  for(const [k,p] of Object.entries(cfg.input_pins))cp("complete input "+k,raw[k],p);
  add("input roles complete with no extra roles",eq(Object.keys(raw),Object.keys(cfg.input_pins)));
  cp("exact immutable current source",source,cfg.expected.source);
  cp("exact actual FirstBit1908 peer",raw.parent_review,cfg.expected.parent_review);
  const roleMap={contract:"output:current_contract",history:"output:complete_history",native_bindings:"output:native_bindings",contract_delta:"output:complete_contract_delta",scope:"output:scope",source:"output:current_source",current_closure:"input:current_closure",native_gate:"input:native_gate",current_driver:"input:current_driver",strict_receipt:"input:strict_receipt",replay_receipt:"input:replay_receipt",imported_receipt:"input:imported_receipt",strict_log:"input:strict_log",replay_log:"input:replay_log",imported_source:"input:imported_source",checkpoint_pending_history:"input:checkpoint_pending_history",publication_history:"input:publication_history"};
  for(const [r,k] of Object.entries(roleMap))cp("author index role "+k,raw[r],IX.roles[k]);
  cp("author index intake",raw.intake,IX.intake);
  cp("author index helpers",raw.author_helpers,IX.roles.helpers);
  cp("author index reproduction",raw.author_reproduction,IX.roles.reproduction);
  cp("intake complete current contract",raw.contract,I.whole_current_source_contract);
  cp("intake complete current native bindings",raw.native_bindings,I.complete_current_native_bindings);
  cp("intake helpers",raw.author_helpers,I.complete_helpers);
  cp("intake reproduction",raw.author_reproduction,I.complete_reproduction);
  add("source author independent from actual reviewer",C.author===cfg.author&&cfg.author!==cfg.reviewer);
  add("current complete source dictionary returned",C.complete_source===source&&C.module===cfg.module&&C.namespace===cfg.namespace);
  add("current source and object contracts exact",pe(C.current_source,cfg.expected.source)&&pe(C.current_native_object,cfg.expected.object)&&pe(I.current_source,cfg.expected.source)&&pe(I.raw_object_identity_only,cfg.expected.object));
  add("historical review labels retained",C.requested_independent_reviewer==="/root"&&C.independent_source_peer===null&&C.canonical_admission===null);

  section="complete current declarations and defining API";
  function declarations(text) {
    const starts=[...text.matchAll(/^(private )?(theorem|def|abbrev|inductive|structure|lemma)\s+([A-Za-z0-9_'.]+)\b/gm)];
    return starts.map((m,i)=>{
      let end=i+1<starts.length?starts[i+1].index:text.length;
      const tail=text.slice(m.index,end);
      const boundary=/^(?:\/--|\/-!|end(?:\s|$)|namespace |#print)/m.exec(tail.slice(m[0].length));
      if(boundary)end=m.index+m[0].length+boundary.index;
      const body=text.slice(m.index,end).trimEnd()+"\n";
      return {name:m[3],kind:m[2],visibility:m[1]?"private":"public",start:m.index,end:m.index+body.length,body};
    });
  }
  function span(label,d,text,pin) {
    add(label+" defining module/name",typeof d.module==="string"&&typeof d.name==="string"&&d.name.length>0);
    add(label+" source identity",pe(d.source,pin));
    add(label+" complete source range",Number.isInteger(d.start)&&Number.isInteger(d.end)&&d.start>=0&&d.end>d.start&&d.end<=text.length&&text.slice(d.start,d.end)===d.body);
    cp(label+" exact UTF8 declaration",d.body,d.span_pin);
    add(label+" declaration name",new RegExp("^(?:private\\s+)?(?:protected\\s+)?(?:noncomputable\\s+)?"+d.kind+"\\s+"+d.name.replaceAll(".","\\.")+"\\b").test(d.body));
    add(label+" starting line",text.slice(0,d.start).split("\n").length===d.line_start);
    add(label+" final line",text.slice(0,d.end).split("\n").length-1===d.line_end);
    let split=d.body.indexOf(":=");
    if(d.kind==="theorem"&&!(d.module==="Init.Data.Nat.Div.Basic"&&d.name==="mod_eq_of_lt"))split=d.body.search(/:=\s*by\b/);
    if(split>=0){
      add(label+" complete proof-delimiter-aware header",d.body.slice(0,split)===d.header);
      add(label+" complete proof or definition value",d.body.slice(split+2).trim()===d.proof);
    } else add(label+" complete equation-style or inductive declaration",d.header===d.body&&d.proof===null);
  }
  const decls=declarations(source), byName=new Map(C.complete_declarations.map(d=>[d.name,d]));
  const publicNames=decls.filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>d.name);
  const endpoints=publicNames.map(n=>cfg.namespace+"."+n);
  const prints=[...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  add("six complete current declarations",decls.length===6&&C.complete_declarations.length===6&&byName.size===6);
  add("four public endpoint declarations",publicNames.length===4&&eq(publicNames,C.public_endpoints));
  add("four exact printed endpoints in source order",eq(prints,publicNames)&&eq(endpoints,N.public_endpoints));
  add("single direct FirstBit import",eq(imports,["P196.Actual196TwoFourteenPZeroAOneNextBit"]));
  add("namespace is exact",source.includes("namespace "+cfg.namespace+"\n")&&source.includes("end "+cfg.namespace+"\n"));
  add("proof source excludes bypass declarations",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b/m.test(source));
  for(const flag of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 20000","set_option maxHeartbeats 4000000"])add("current source option "+flag,source.includes(flag));
  for(let i=0;i<decls.length;i++){
    const a=decls[i],b=C.complete_declarations[i];
    add("independently recovered declaration "+a.name,["name","kind","visibility","start","end","body"].every(k=>eq(a[k],b[k])));
    span("current "+a.name,b,source,C.current_source);
  }
  const rowMap=new Map(CL.rows.map(r=>[r.module,r])),docMap=new Map(C.complete_defining_documents.map(d=>[d.module,d]));
  const documentQualifications=[];let interfaceCount=0;
  add("ten unique complete defining documents",C.complete_defining_documents.length===10&&docMap.size===10);
  for(const d of C.complete_defining_documents){
    cp("complete defining source "+d.module,d.complete_source,d.source);
    const row=rowMap.get(d.module);
    if(row){
      add("defining source joins execution closure "+d.module,pe(d.source,row.source));
      add("defining imports join execution closure "+d.module,eq([...d.complete_source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),row.imports));
      documentQualifications.push({module:d.module,source:d.source,scope:"EXACT_EXECUTION_CLOSURE_DEFINING_SOURCE",selected_count:d.selected.length});
    } else {
      add("explicit supplemental standard definition "+d.module,d.module==="Init.Data.Nat.Div.Basic");
      documentQualifications.push({module:d.module,source:d.source,scope:"PINNED_STANDARD_SOURCE_SUPPLEMENT_NOT_PROJECT_OBJECT",selected_count:d.selected.length});
    }
    for(const s of d.selected){interfaceCount++;add("selected module ownership "+s.name,s.module===d.module);span("selected "+d.module+"."+s.name,s,d.complete_source,d.source);}
  }
  add("all twenty-four selected interfaces retained",interfaceCount===24&&C.selected_interface_count===24);
  const select=(role,name)=>C.complete_defining_documents.find(d=>d.role===role).selected.find(d=>d.name===name);
  const priorHistory=select("parent_next","PZeroAOneFurtherHistory"),currentHistory=byName.get("PZeroAOneCorrelatedHistory");
  add("complete prior SAME history retained verbatim",currentHistory.proof.startsWith(priorHistory.proof+" ∧\n"));
  add("exact history mirror is full current definition",C.exact_current_history_definition===currentHistory.body.trimEnd());
  add("exact endpoint mirror is full current declaration",eq(C.exact_current_endpoint,byName.get("pzero_aone_correlated_history")));
  const finalProof=byName.get("pzero_aone_correlated_history").proof;
  for(const token of ["⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hportskeep,","g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,","hw2,hcols2,hnext,hpj,hpositive,hcorr⟩","actual_aone_pzero_correlated_case (t-11) W z r b c k a l m n x w h","hW hz hr hb hc hk hbc (hpositive hp0) hh hno' hnext'"])
    add("same-witness reassembly "+token,finalProof.includes(token));
  for(const token of ["Canonical (orbit 196 (t-9)) f Q","Q+1 = K","Q+4 = L","Canonical (orbit 196 (t-11)) h W","W+1 = H","W+5 = L","t-11 < t","W < L","(∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i)","(∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i)"])
    add("retained exact history field "+token,currentHistory.body.includes(token)&&priorHistory.body.includes(token));
  add("new conclusion stays conditional on p zero",currentHistory.body.includes("(p = 0 → a = 1 ∧ z+b = 1"));
  add("surviving b zero row and width remain exact",currentHistory.body.includes("wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W"));
  add("all author current dispositions bind full current spans",C.mathematical_dispositions.length===6&&C.mathematical_dispositions.every(d=>eq(d.whole_declaration,byName.get(d.name))));
  add("definition coefficients unchanged from original port formula",byName.get("AOneSourceFourth").proof==="10*b+(2+3*z+2*r+9*c)/2-(z+4*b)+9*k"&&select("parent_growing","AOneGrowingPorts").proof.includes("(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k"));

  section="complete source and metadata reversals";
  add("three full source versions and two failed repair steps",HIST.source_versions.length===3&&HIST.complete_repair_deltas.length===2&&HIST.complete_failures.length===2);
  const versionDecls=HIST.source_versions.map(v=>declarations(v.complete_source));
  for(let i=0;i<3;i++){
    const v=HIST.source_versions[i];cp("complete source version "+i,v.complete_source,v.identity);
    add("source version contains same six declaration names "+i,eq(versionDecls[i].map(d=>d.name),decls.map(d=>d.name)));
    const vp=[...v.complete_source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
    add("source version same print order "+i,eq(vp,publicNames));
    for(let j=0;j<6;j++){
      const d=versionDecls[i][j],c=decls[j];
      const a=d.body.slice(0,d.body.indexOf(":=")),b=c.body.slice(0,c.body.indexOf(":="));
      add("unchanged header v"+i+" "+d.name,a===b);
      if(d.name!=="aone_pzero_original_bit_correlations")add("unchanged entire other body v"+i+" "+d.name,d.body===c.body);
    }
  }
  add("final complete source version is current",HIST.source_versions[2].complete_source===source);
  const sourceDirections=[];
  for(let i=0;i<2;i++){
    const delta=HIST.complete_repair_deltas[i],old=HIST.source_versions[i],next=HIST.source_versions[i+1],failure=HIST.complete_failures[i];
    cp("whole recorded source delta "+i,J(delta),IX.roles["input:repair_"+(i===0?"one":"two")]);
    add("source delta input and output pins "+i,pe(delta.old_source,old.identity)&&pe(delta.new_source,next.identity));
    add("exact three replacement regions "+i,delta.edits.length===3);
    let t=old.complete_source;
    for(let j=0;j<delta.edits.length;j++){
      const e=delta.edits[j],count=t.split(e.old).length-1;
      add("unique forward edit "+i+"/"+j,count===e.count&&e.count===1);
      t=t.replace(e.old,e.new);
    }
    add("whole source forward "+i,t===next.complete_source);
    sourceDirections.push({step:i,direction:"forward",before:old.identity,after:next.identity,exact:t===next.complete_source});
    t=next.complete_source;
    for(let j=delta.edits.length-1;j>=0;j--){
      const e=delta.edits[j],count=t.split(e.new).length-1;
      add("unique reverse edit "+i+"/"+j,count===e.count&&e.count===1);
      t=t.replace(e.new,e.old);
    }
    add("whole source reverse "+i,t===old.complete_source);
    sourceDirections.push({step:i,direction:"reverse",before:next.identity,after:old.identity,exact:t===old.complete_source});
    cp("whole original failed gate "+i,J(failure.gate),delta.failure);
    cp("whole original strict diagnostic "+i,failure.diagnostic,delta.diagnostic);
    add("failed source identity retained "+i,pe(failure.gate.source,old.identity));
    add("strict failure not admitted "+i,failure.gate.status==="FAILED_CORRELATION_STRICT"&&failure.gate.new_admission_claimed===false&&failure.gate.target_replay_invocations===0&&failure.gate.target_imported_audit_invocations===0);
    add("failure has exact one nonzero strict stage "+i,failure.gate.stages.length===1&&failure.gate.stages[0].exit_code===1&&failure.gate.stages[0].status==="failed"&&!failure.gate.stages[0].wall_timeout);
    add("failed diagnostics remain failed evidence "+i,failure.diagnostic.includes("error:")&&failure.diagnostic.includes("sorryAx"));
    cp("failed stage log pin "+i,failure.diagnostic,failure.gate.stages[0].log_pin);
  }
  const original=HIST.complete_original_contract;
  cp("complete original contract pin",J(original),D.before);
  cp("complete current contract pin",raw.contract,D.after);
  cp("complete original intake pin",J(HIST.complete_original_intake),IX.roles["input:original_intake"]);
  cp("complete original index pin",J(HIST.complete_original_index),IX.roles["input:original_index"]);
  cp("complete original closed reproduction pin",J(HIST.complete_original_reproduction_receipt),IX.roles["input:original_reproduction"]);
  function applyDocument(base,edits,reverse) {
    const out=JSON.parse(JSON.stringify(base)),list=reverse?[...edits].reverse():edits;
    for(const e of list){
      let o=out;
      for(const k of e.path.slice(0,-1))o=o[k];
      const k=e.path.at(-1),beforeExists=reverse?e.after_exists:e.before_exists,before=reverse?e.after:e.before;
      add((reverse?"reverse":"forward")+" metadata old field "+e.path.join("."),Object.hasOwn(o,k)===beforeExists&&(!beforeExists||eq(o[k],before)));
      const afterExists=reverse?e.before_exists:e.after_exists,value=reverse?e.before:e.after;
      if(afterExists)o[k]=JSON.parse(JSON.stringify(value));else delete o[k];
    }
    return out;
  }
  const forward=applyDocument(original,D.edits,false),reverse=applyDocument(C,D.edits,true);
  add("complete contract forward bytes",J(forward)===raw.contract);
  add("complete contract reverse bytes",J(reverse)===J(original));
  add("all twenty-five current metadata changes retained",D.edits.length===25&&D.complete_forward_verified===true&&D.complete_reverse_verified===true);
  add("all old full defining documents remain exact",eq(original.complete_defining_documents,C.complete_defining_documents)&&D.unchanged_defining_documents===10&&D.unchanged_selected_interfaces===24);
  add("author preserved old reproductions and parent invocations",HIST.old_reproductions_repeated===0&&HIST.parent_proof_invocations===0);
  add("published pending checkpoint history remains exact",eq(HIST.complete_CP154_pending_boundary,P("checkpoint_pending_history")));
  add("publication-only interruptions retained",eq(HIST.publication_only_history,P("publication_history")));

  section="complete execution closure and actual parent authority";
  add("127 distinct closure rows with126 unchanged parents",CL.rows.length===127&&rowMap.size===127&&CL.counts.modules===127&&CL.counts.parent_modules===126);
  add("old full126-row parent closure preserved",eq(CL.rows.slice(0,-1),PC.rows));
  add("old complete topological order preserved",eq(CL.topological_order.slice(0,-1),PC.topological_order));
  add("old194 full project edge records preserved",PC.project_edges.length===194&&eq(CL.project_edges.slice(0,-1),PC.project_edges));
  add("old3 complete standard edges preserved",eq(CL.standard_edges,PC.standard_edges)&&CL.standard_edges.length===3);
  add("current graph counts exact",CL.project_edges.length===195&&CL.counts.project_edges===195&&CL.counts.standard_edges===3);
  add("no missing source or original identity mismatch",CL.missing_import_sources.length===0&&CL.original_parent_hash_mismatches.length===0);
  add("omitted original128-map entries unchanged",eq(CL.omitted_original_modules,PC.omitted_original_modules));
  const order=new Map(CL.topological_order.map((m,i)=>[m,i]));
  add("topological names exact and unique",order.size===127&&eq(CL.rows.map(r=>r.module),CL.topological_order));
  const normalize=e=>Array.isArray(e)?e:[e.from,e.to];
  const edgeSet=new Set(CL.project_edges.map(e=>JSON.stringify(normalize(e))));
  const stdSet=new Set(CL.standard_edges.map(e=>JSON.stringify(normalize(e))));
  add("all project edges unique",edgeSet.size===195);
  add("single current direct import edge",eq(normalize(CL.project_edges.at(-1)),[cfg.module,imports[0]]));
  for(const r of CL.rows){
    add("row has full source identity "+r.module,typeof r.source.blob==="string"&&r.source.blob.length===40&&typeof r.source.sha256==="string"&&r.source.sha256.length===64&&r.source.bytes>0);
    add("row imports unique "+r.module,new Set(r.imports).size===r.imports.length);
    for(const dep of r.imports){
      const key=JSON.stringify([r.module,dep]);
      add("exact imported edge "+r.module+" -> "+dep,rowMap.has(dep)?edgeSet.has(key):stdSet.has(key));
      if(rowMap.has(dep))add("dependency before consumer "+r.module+" -> "+dep,order.get(dep)<order.get(r.module));
    }
    const path=Object.keys(N.sources).find(p=>p.endsWith(r.module.replaceAll(".","/")+".lean"));
    add("native complete source snapshot "+r.module,!!path&&pe(N.sources[path],r.source));
    if(r.module!==cfg.module){
      add("parent complete object identity "+r.module,!!r.object&&r.object.blob.length===40&&r.object.sha256.length===64&&r.object.bytes>0);
      const opath=Object.keys(N.parent_objects).find(p=>p.endsWith(r.module.replaceAll(".","/")+".olean"));
      add("native complete parent object snapshot "+r.module,!!opath&&pe(N.parent_objects[opath],r.object));
      const copy=NB.complete_parent_copy.rows.find(x=>x.module===r.module);
      add("independent unchanged parent source copy "+r.module,!!copy&&pe(copy.source,r.source)&&copy.source_action==="new_independent_copy");
      add("independent unchanged parent object copy "+r.module,!!copy&&pe(copy.object,r.object)&&copy.object_action==="new_independent_copy");
    }
  }
  const candidate=CL.rows.at(-1),parent=rowMap.get(imports[0]);
  add("authored candidate row retains pre-execution object null",candidate.module===cfg.module&&candidate.object===null&&pe(candidate.source,cfg.expected.source)&&eq(candidate.imports,imports)&&candidate.authority==="Published source-only Correlation candidate");
  add("native snapshots have exact complete counts",Object.keys(N.sources).length===127&&Object.keys(N.parent_objects).length===126);
  add("parent copy is full zero-proof zero-decode receipt",NB.complete_parent_copy.parent_count===126&&NB.complete_parent_copy.source_count===127&&NB.complete_parent_copy.parent_proof_invocations===0&&NB.complete_parent_copy.source_and_object_decodes===0&&NB.complete_parent_copy.old_workspace_unchanged===true);
  add("parent object sum exact",NB.complete_parent_copy.object_bytes===CL.rows.slice(0,-1).reduce((n,r)=>n+r.object.bytes,0));
  add("actual FirstBit review passed1908 independently",PR.reviewer==="/root/orbit_route"&&PR.counts.total===1908&&PR.counts.failed===0&&PR.candidate_findings.length===0&&PR.candidate_changes.length===0);
  add("actual FirstBit exact source and object joins",pe(PR.current_source,parent.source)&&pe(PR.current_raw_object,parent.object));
  cp("parent actual intake binds exact peer",raw.parent_review,PI.review);
  cp("parent actual intake binds exact index",raw.parent_index,PI.complete_index);
  cp("parent actual native gate matches current caller",raw.parent_native_gate,N.parent_native_gate);
  add("parent recovery gate and original same-object identities",pe(PN.source,parent.source)&&pe(PN.object,parent.object)&&PN.status==="PASSED_RECOVERY_STRICT_REPLAY_IMPORTED8");
  add("current contract parent recovery seal unchanged",eq(NB.complete_parent_recovery_seal,PS)&&eq(HIST.complete_parent_recovery_seal,PS));
  cp("current contract parent recovery seal locator",raw.parent_recovery_seal,C.actual_parent_recovery.seal);
  cp("current contract parent recovery gate locator",raw.parent_native_gate,C.actual_parent_recovery.gate);
  add("current parent peer additive without rewriting old labels",C.actual_parent_source_peer.blob==="1302f4518c206a84205f3bb6e5b72745c239c92c"&&PR.canonical_adoption_separate===true);
  add("inherited semantic scope not promoted",C.dependency_semantic_qualification.includes("not silently promoted")&&NB.full_inherited_semantic_review!==true);

  section="complete current native and transport bindings";
  add("whole native result and pre-gate closure returned",eq(NB.complete_native_result,N)&&eq(NB.complete_pre_gate_closure,CL));
  cp("whole plan pinned by executed native result",J(NB.complete_plan),N.plan);
  cp("whole current driver pinned by result",raw.current_driver,N.driver);
  cp("whole native gate pinned by contract",raw.native_gate,C.current_native_gate);
  add("current native passed exact four",N.status==="PASSED_STRICT_REPLAY_IMPORTED4"&&N.module===cfg.module&&N.new_candidate_endpoints===4);
  add("current native source and object exact",pe(N.source,cfg.expected.source)&&pe(N.object,cfg.expected.object)&&pe(NB.source,N.source)&&pe(NB.object,N.object));
  add("current native has three passed stages",N.stages.length===3&&N.stages.every(s=>s.status==="passed"&&s.exit_code===0&&!s.wall_timeout));
  add("current native invocation boundary",N.new_strict_invocations===1&&N.target_replay_invocations===1&&N.target_imported_audit_invocations===1&&N.parent_proof_invocations===0);
  add("current native no admission or global claim",N.new_admission_claimed===false&&N.actual196_resolved===false&&N.independent_source_peer_status==="PENDING");
  add("same-object and all input preservation flags",N.all_parent_objects_unchanged===true&&N.all_source_texts_unchanged===true&&N.same_object_replay_and_audit===true&&N.recovered_object_readonly_independent===true);
  add("pinned compiler exact",N.compiler.sha256===cfg.expected.compiler_sha256&&eq(N.compiler,NB.complete_plan.compiler));
  add("pinned official checker exact",N.checker.sha256===cfg.expected.checker_sha256&&N.checker.commit===cfg.expected.checker_commit&&eq(N.checker,NB.complete_plan.checker));
  add("exact source imports and public endpoints in gate",eq(N.imports,imports)&&eq(N.public_endpoints,endpoints));
  add("strict limits preserved",eq(N.limits,NB.complete_plan.strict_limits)&&N.limits.threads===1&&N.limits.cpu_seconds===1200&&N.limits.wall_seconds===1210&&N.limits.address_space_bytes===8589934592);
  for(let i=0;i<3;i++){
    const role=["strict_receipt","replay_receipt","imported_receipt"][i],st=P(role);
    add("whole current stage receipt "+role,eq(st,N.stages[i]));
    add("stage limits and isolated Lean path "+role,eq(st.limits,N.limits)&&st.LEAN_NUM_THREADS==="1"&&st.LEAN_PATH.endsWith("/recovered153-cap-correlation/lib")&&st.cwd.endsWith("/sources003"));
  }
  add("strict command checks warnings and exact source",N.stages[0].command[0]===N.compiler.path&&N.stages[0].command.includes("-DwarningAsError=true")&&N.stages[0].command.includes("-j1")&&N.stages[0].command.at(-1).endsWith(cfg.module.replaceAll(".","/")+".lean"));
  add("official same-object replay command",eq(N.stages[1].command,[N.checker.path,cfg.module]));
  add("imported audit strict command",N.stages[2].command[0]===N.compiler.path&&N.stages[2].command.includes("-DwarningAsError=true")&&N.stages[2].command.at(-1).endsWith("/ImportedAudit.lean"));
  cp("strict complete text log",raw.strict_log,N.stages[0].log_pin);
  cp("official complete text log",raw.replay_log,N.stages[1].log_pin);
  cp("imported complete text log uses same exact endpoint output",raw.strict_log,N.stages[2].log_pin);
  add("official replay log is empty success",raw.replay_log==="");
  const observed={};
  for(const m of raw.strict_log.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs))
    observed[m[1]]=(m[2]||"").split(",").map(x=>x.trim()).filter(Boolean);
  add("all four ordered axiom maps exact",eq(Object.keys(observed),endpoints)&&eq(observed,N.strict_axioms)&&eq(observed,N.imported_axioms)&&eq(observed,C.current_native_axioms));
  for(const [name,axs] of Object.entries(observed))add("allowed unique actual axiom subset "+name,axs.length===new Set(axs).size&&axs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  const expectedAudit="import "+cfg.module+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join("");
  add("whole imported audit source exact",raw.imported_source===expectedAudit);
  for(const guard of [
    "assert __debug__ and not RUN.exists()","assert PLAN[\"required_parent_count\"]==126 and len(CLOSURE[\"rows\"])==127",
    "assert path.is_file() and not path.is_symlink()","assert info.st_nlink==1","stat.S_IMODE(info.st_mode)==0o444",
    "assert actual==expected","assert set(str(p) for p in LIB.rglob(\"*.olean\"))==set(snapshot)",
    "assert selected==endpoints and len(endpoints)==4","assert list(observed)==endpoints",
    "len(value)==len(set(value)) and set(value)<=set(PLAN['allowed_axioms'])","assert imported==strict_axioms",
    "for p,h in snapshot.items():checked_file(Path(p),h)","for p,h in source_snapshot.items():checked_file(Path(p),h)",
    "checked_file(obj,op)","os.killpg(proc.pid,signal.SIGKILL)","start_new_session=True",
    "ENV.pop(\"LEAN_SYSROOT\",None)","PLAN[\"compiler\"][\"path\"]).parent",
    "assert not libobj.exists()","with libobj.open(\"xb\")","with path.open('xb')"
  ])add("read complete current driver guard "+guard,raw.current_driver.includes(guard));
  const plan=NB.complete_plan;
  cp("plan complete authored closure pin",raw.current_closure,plan.expected_parent_closure);
  add("plan current source and parent count",pe(plan.source,N.source)&&plan.required_parent_count===126);
  for(const [key,role] of [["observed_failure","input:failure_one"],["previous_attempt_failure","input:failure_two"],["repair_delta","input:repair_one"],["latest_repair_delta","input:repair_two"]])
    add("plan exact preserved history locator "+key,pe(plan[key],IX.roles[role]));
  const tr=NB.transport.complete_result;
  add("once-only closed transport counts",tr.status==="ENCODED_ONCE_NEW_CHECKED_OBJECT"&&tr.counts.objects===1&&tr.counts.zlib_calls===1&&tr.counts.base64_calls===1&&tr.counts.decodes===0&&tr.counts.parent_proofs===0);
  add("transport full source object gate joins",pe(tr.source,N.source)&&pe(tr.raw_object,N.object)&&pe(tr.native_gate,H(raw.native_gate)));
  add("transport final packet joins exact current contract",pe(tr.packet,C.current_object_transport)&&pe(tr.packet,NB.transport.packet)&&pe(tr.raw_object,NB.transport.raw));
  add("transport current original bytes preserved",tr.input_unchanged===true&&tr.further_encoding_for_this_window_forbidden===true);
  cp("complete transport result serialized identity",J(tr),NB.transport.result);
  cp("complete evidence index serialized identity",J(NB.complete_evidence_index),IX.roles["input:evidence_index"]);
  add("complete evidence24 files and3 attempts",NB.complete_evidence_index.rows.length===24&&NB.complete_evidence_index.counts.strict_attempts===3&&NB.complete_evidence_index.counts.successful_strict===1&&NB.complete_evidence_index.counts.replays===1&&NB.complete_evidence_index.counts.imported_audits===1);
  for(const row of NB.complete_evidence_index.rows){
    const key=row.gate==="gate003"?"current_native:"+row.file:(row.gate==="gate001"?"failure001:":"failure002:")+row.file;
    add("full evidence physical locator "+row.gate+"/"+row.file,pe(row.pin,IX.roles[key]));
  }

  section="closed author replay and read-only physical identities";
  add("closed author reproduction exact status",AR.status==="PASS_COMPLETE_CURRENT_REPRODUCTION"&&AR.counts.input_roles===41&&AR.counts.whole_outputs===7&&AR.counts.complete_returned_objects===3&&AR.counts.checks===66&&AR.counts.failed===0&&AR.counts.author_data===686);
  add("closed author check bodies all pass",AR.checks.length===66&&AR.checks.every(x=>x.passed===true));
  add("closed author proof/codec repetition counts zero",AR.counts.old_reproductions===0&&AR.counts.native_invocations===0&&AR.counts.codec_invocations===0);
  for(const [role,ourRole] of Object.entries({current_contract:"contract",complete_history:"history",native_bindings:"native_bindings",complete_contract_delta:"contract_delta",scope:"scope",current_source:"source"}))
    cp("existing helper whole output pin "+role,raw[ourRole],AH.expected_outputs[role]);
  add("four physical observations complete",PH.status==="PASS_READONLY_EXACT_FOUR_FILES"&&PH.files.length===4&&eq(PH.plan,PP));
  for(const r of PH.files){
    add("physical file exact full identity "+r.role,pe(r.expected,r.actual));
    add("physical file independent readonly "+r.role,r.regular_file===true&&r.symlink===false&&r.mode==="0444"&&r.nlink===1&&r.exact===true);
    const expected=r.role==="current_source"?N.source:r.role==="current_object"?N.object:r.role==="direct_parent_source"?parent.source:parent.object;
    add("physical file current authority "+r.role,pe(r.actual,expected));
  }
  add("physical observation no execution or codec",PH.proof_invocations===0&&PH.object_decodes===0&&PH.object_encodings===0&&PH.parent_rebuilds===0);
  add("complete six mathematical dispositions and3 repair dispositions",cfg.mathematics.length===6&&cfg.repair_dispositions.length===3);
  add("scope keeps12 boundaries",cfg.scope.length===12);

  const failed=checks.filter(x=>!x.pass),mathCount=cfg.mathematics.length+cfg.repair_dispositions.length;
  const counts={DATA:checks.length,mathematical_dispositions:cfg.mathematics.length,public_endpoint_dispositions:4,repair_dispositions:cfg.repair_dispositions.length,scope:cfg.scope.length,total:checks.length+mathCount+cfg.scope.length,failed:failed.length};
  const completedClosure=JSON.parse(JSON.stringify(CL));
  completedClosure.schema="Orbit.CorrelationPeer.AdditiveCompletedClosure.v1";
  completedClosure.authored_pre_execution_closure=pins.current_closure;
  completedClosure.rows[completedClosure.rows.length-1]={...candidate,object:N.object,authority:"EXACT_CURRENT_NATIVE_STRICT_REPLAY_IMPORTED4_WITH_ADDITIVE_ORBIT_SOURCE_PEER"};
  completedClosure.current_native_gate=pins.native_gate;
  completedClosure.actual_current_parent_peer=pins.parent_review;
  completedClosure.original_authored_metadata_unchanged=true;
  completedClosure.canonical_adoption="SEPARATE_PENDING";
  const parentQualification={schema:"Orbit.CorrelationPeer.FirstBitCurrentAuthority.v1",actual_reviewer:"/root/orbit_route",review:pins.parent_review,intake:pins.parent_intake,index:pins.parent_index,source:parent.source,object:parent.object,complete_review:PR,creation_time_parent_peer:C.actual_parent_source_peer,complete_recovery_seal:PS,historical_encoded_packet_status:"LOST_NOT_REPRODUCED",old_labels_unchanged:true,scope:"Current exact FirstBit1908 is additive. Accepted ancestor proof authorities remain reused; no whole inherited review promotion."};
  const audit={schema:"Orbit.CorrelationPeer.CompleteAudit.v1",reviewer:cfg.reviewer,status:failed.length?"FAILED_DATA_REVIEW":"PASS_COMPLETE_DATA_REVIEW",counts,checks,failures:failed,input_pins:pins,candidate_source_changes:[],qualification:"Pure metadata/source correspondence checks. Current mathematical proof dispositions are explicitly separate."};
  const bindings={schema:"Orbit.CorrelationPeer.CompleteBindings.v1",reviewer:cfg.reviewer,status:failed.length?"DATA_FINDINGS":"COMPLETE_CURRENT_BINDINGS",module:cfg.module,current_source:N.source,current_object:N.object,complete_current_contract:C,complete_authored_import_closure:CL,complete_additive_completed_closure:completedClosure,complete_current_native_bindings:NB,actual_FirstBit1908:parentQualification,defining_document_qualifications:documentQualifications,complete_original_history_definition:priorHistory,complete_current_history_definition:currentHistory,complete_current_endpoint:byName.get("pzero_aone_correlated_history"),complete_mathematical_dispositions:cfg.mathematics.map(d=>({...d,whole_declaration:byName.get(d.name)})),complete_repair_dispositions:cfg.repair_dispositions,scope:cfg.scope,candidate_findings:failed,candidate_changes:[],canonical_adoption:"SEPARATE_PENDING"};
  const history={schema:"Orbit.CorrelationPeer.CompletePreservedHistory.v1",complete_author_history:HIST,complete_contract_delta:D,verified_whole_source_directions:sourceDirections,verified_complete_contract_forward:H(J(forward)),verified_complete_contract_reverse:H(J(reverse)),complete_author_scope:S,closed_author_reproduction:AR,closed_author_reproduction_repeated:0,complete_checkpoint_pending_history:P("checkpoint_pending_history"),complete_publication_only_history:P("publication_history"),reviewer_preparation:cfg.reviewer_preparation_notes,complete_physical_plan:PP,complete_physical_readback:PH,original_contract_and_closure_unchanged:true};
  const out={audit:J(audit),bindings:J(bindings),history:J(history)};
  const review={schema:"Orbit.CorrelationPeer.CompleteReview.v1",reviewer:cfg.reviewer,author:cfg.author,status:failed.length?"FINDINGS_PRESENT":"COMPLETE_INDEPENDENT_SOURCE_MATHEMATICS_API_CLOSURE_NATIVE_HISTORY_PASS",counts,module:cfg.module,current_source:N.source,current_raw_object:N.object,complete_current_source_contract:pins.contract,complete_authored_import_closure:pins.current_closure,complete_additive_completed_closure:H(J(completedClosure)),current_native_gate:pins.native_gate,object_transport:C.current_object_transport,complete_author_intake:pins.intake,complete_author_index:pins.index,closed_author_reproduction:pins.author_reproduction,actual_current_FirstBit1908:{review:pins.parent_review,intake:pins.parent_intake,index:pins.parent_index},complete_independent_audit:H(out.audit),complete_current_bindings:H(out.bindings),complete_preserved_history:H(out.history),bounded_physical_readback:pins.physical_readback,mathematical_dispositions:cfg.mathematics,repair_dispositions:cfg.repair_dispositions,scope:cfg.scope,candidate_findings:failed,candidate_changes:[],new_proof_invocations:0,object_decodes:0,object_encodings:0,accepted_parent_rebuilds:0,closed_author_reproductions_repeated:0,canonical_adoption_separate:true,original_requested_reviewer_labels_preserved:true,actual_current_reviewer:cfg.reviewer};
  out.review=J(review);return out;
}