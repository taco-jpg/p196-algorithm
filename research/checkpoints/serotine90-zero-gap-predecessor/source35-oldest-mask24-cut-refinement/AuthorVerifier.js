function verifyActual267MaskTwentyFour(input, U) {
  "use strict";
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const identity=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
  const valid=(raw,id)=>typeof raw==="string"&&same(identity(raw),id);
  const bare=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
  const imports=raw=>[...raw.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const file=kind=>input.files.find(f=>f.kind===kind);
  const source=file("lean_source").body,audit=file("full_imported_audit").body;
  const api=JSON.parse(file("full_api").body),types=JSON.parse(file("full_types").body),closure=JSON.parse(file("source_closure").body);
  const parentApi=JSON.parse(input.parent.files.find(f=>f.kind==="full_api").body);
  const parentClosure=JSON.parse(input.parent.files.find(f=>f.kind==="source_closure").body);
  const parentTypes=JSON.parse(input.parent.files.find(f=>f.kind==="full_types").body);
  const genericApi=JSON.parse(input.supplier.api.body);
  const byModule=new Map(input.sources.map(s=>[s.module,s]));
  function publicCaller(h) {
    const first=/^(theorem\s+(\S+)|example)/.exec(h);
    if(!first)throw Error("public header");
    const start=first[0].length;let i=start;const args=[],groups=[];
    while(true) {
      while(/\s/.test(h[i]||"")&&i<h.length)i++;
      if(h[i]===":")return {args,groups,caller:h.slice(start,i+1),result:h.slice(i+1)};
      if(h[i]!=="(")throw Error("non-explicit caller at "+i);
      const begin=i;let depth=0;
      do {if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}while(depth&&i<h.length);
      if(depth)throw Error("caller unclosed");
      const body=h.slice(begin+1,i-1);let d=0,c=-1;
      for(let j=0;j<body.length;j++){if("([{".includes(body[j]))d++;if(")]}".includes(body[j]))d--;if(body[j]===":"&&d===0){c=j;break;}}
      if(c<0)throw Error("typed caller missing");
      args.push(...body.slice(0,c).trim().split(/\s+/));groups.push(h.slice(begin,i));
    }
  }
  function codeWithoutComments(raw) {
    let out="",depth=0,string=false,line=false,escape=false;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],n=raw[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}else if(c==="\n")out+="\n";continue;}
      if(string){out+=c;if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c==='"')string=false;continue;}
      if(c==="-"&&n==="-"){line=true;i++;continue;}
      if(c==="/"&&n==="-"){depth=1;i++;continue;}
      if(c==='"')string=true;out+=c;
    }
    return {code:out,balanced:depth===0&&!string};
  }
  const module="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestMaskTwentyFourCutRefinement";
  const name="original88_retained_oldest_mask_twenty_four_cut_refinement";
  const oldName="original88_retained_oldest_mask_eight_nongrowth";
  const oldModule="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestMaskEightNongrowth";
  const genericModule="P196.Actual196NongrowthAdjacency.ZeroGapMaskTwentyFourIncomingCutRefinement";
  const genericName="mask_twenty_four_incoming_profile_with_cut_restriction";
  const args=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
  const witnesses=["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z","r","R","s","S","sa","sb","sc","sd","se","sf","sg","s1","S1","s2","S2","s3","S3","s4","S4"];
  const h=api.target.full_header,ph=input.parent.full_header,gh=input.supplier.full_header;
  const call=publicCaller(h),pcall=publicCaller(ph),gcall=publicCaller(gh);
  const parentSource=byModule.get(oldModule).body;
  const lex=codeWithoutComments(source);
  add("input.schema",input.schema==="p196-original18-mask24-actual-complete-input-v1");
  add("input.utility",valid(input.utility.body,input.utility.identity)&&input.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  add("input.six-files",input.files.length===6&&new Set(input.files.map(f=>f.path)).size===6);
  for(const f of input.files)add("file.identity."+f.kind,valid(f.body,f.identity));
  for(const [key,v] of Object.entries(input.supplier))if(v&&typeof v==="object"&&typeof v.body==="string")add("supplier.identity."+key,valid(v.body,v.identity));
  for(const [key,v] of Object.entries(input.parent))if(v&&typeof v==="object"&&typeof v.body==="string")add("parent.identity."+key,valid(v.body,v.identity));
  for(const f of input.parent.files)add("parent.file."+f.kind,valid(f.body,f.identity));
  add("parent.source-fixed",identity(parentSource).computed_git_blob==="60d53e1ced16aa5979e517e0cf335e5c48fd2330");
  add("parent.index-fixed",input.parent.index.identity.computed_git_blob==="f9e5c8997c6e48520ff8f6e725e6d3d795bd48e2");
  add("parent.peer-fixed",input.parent.peer.identity.computed_git_blob==="a736c7021a2d34eed154c41aa0c9dc2da9ae662a");
  add("supplier.source-fixed",input.supplier.source.identity.computed_git_blob==="a4e3855469b9f87bd7bdc05543803fcff46310f1");
  add("supplier.audit-fixed",input.supplier.audit.identity.computed_git_blob==="b305cee4d02f2c2bb1559f29643c12355fe05137");
  add("supplier.index-fixed",input.supplier.index.identity.computed_git_blob==="3aa4944bc09cac7e59d0ce9188e2a317d7efe41a");
  add("supplier.source-present",byModule.get(genericModule).body===input.supplier.source.body);
  add("supplier.full25",gcall.args.length===25&&genericApi.target.arity===25);
  add("supplier.source-header",input.supplier.source.body.includes(gh+" := by"));
  add("supplier.full-audit",input.supplier.audit.body.includes(gh.replace("theorem "+genericName,"example")+" := by"));
  add("supplier.pending",genericApi.native===null&&genericApi.accepted_object===null);
  add("current.module",api.target.module===module&&api.target.endpoint===name);
  add("current.source-api",same(identity(source),api.target.source));
  add("current.audit-api",same(identity(audit),api.target.audit));
  add("current.scope",same(api.scope,{current_modules:1,current_full_endpoints:1,current_full_arguments:18,old_selected_terms:266,current_selected_terms:267,same_witnesses:35}));
  add("current.header-full",source.includes(h+" := by"));
  add("current.audit-header-full",audit.includes(h.replace("theorem "+name,"example")+" := by"));
  add("current.types-full",types.target.full_header===h&&types.target.full_audit===audit&&types.parent_full18_header===ph&&types.supplier_full25_header===gh);
  add("current.exact-caller",call.caller===pcall.caller&&same(call.args,args));
  add("current.full18",call.args.length===18&&api.target.arity===18&&same(api.target.arguments,args));
  add("current.audit-all-arguments",audit.includes("exact "+module+"."+name+"\n    "+args.join(" ")));
  add("current.one-endpoint",(lex.code.match(/^theorem\b/gm)||[]).length===1&&(audit.match(/^example\b/gm)||[]).length===1);
  add("current.no-private-proof",(lex.code.match(/^private theorem\b/gm)||[]).length===0);
  add("current.no-proof-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(lex.code));
  add("current.comments-balanced",lex.balanced);
  add("current.options-parent-literal",same(source.match(/^set_option .+$/gm),parentSource.match(/^set_option .+$/gm)));
  add("current.imports",same(imports(source),[oldModule,genericModule]));
  add("current.audit-import",same(imports(audit),[module]));
  add("current.axiom-print",source.includes("#print axioms "+name)&&audit.includes("#print axioms "+module+"."+name));
  const renamed=ph.replace("theorem "+oldName,"theorem "+name),ext=input.derivation.literal_extension;
  add("header.exact-single-extension",h===renamed.slice(0,-3)+ext+renamed.slice(-3));
  add("header.extension-literal",ext===" ∧\n                "+types.same_witness_extension);
  add("header.no-new-caller",api.retention.new_caller_premises===0&&call.caller===pcall.caller);
  add("header.no-new-selected-witnesses",api.retention.new_selected_witnesses===0&&same(api.retention.same_witness_names,witnesses));
  const oldCtor=input.parent.constructor,newCtor=api.retention.new_constructor;
  const oldTerms=oldCtor.slice(1,-1).split(/,\s*/),newTerms=newCtor.slice(1,-1).split(/,\s*/);
  add("constructor.exact-prefix",newCtor===oldCtor.slice(0,-1)+", hMaskTwentyFourCuts⟩");
  add("constructor.old269",oldTerms.length===269&&same(oldTerms.slice(0,3),["hPrior","hAge","hFirst"]));
  add("constructor.new270",newTerms.length===270&&newTerms[269]==="hMaskTwentyFourCuts");
  add("constructor.metadata",types.parent_selected_constructor===oldCtor&&types.current_selected_constructor===newCtor&&api.retention.old_constructor===oldCtor);
  add("constructor.literal-final-return",source.includes("  exact "+newCtor+"\n"));
  add("constructor.literal-obtain",source.includes("obtain ⟨"+oldTerms.slice(3).join(", ")+"⟩ := hSelected"));
  add("constructor.all266-returned",api.retention.old_selected_terms===266&&api.retention.added_terms===1&&api.retention.total_selected_terms===267);
  add("constructor.same35",api.retention.old_witnesses===35&&api.retention.total_witnesses===35&&witnesses.every(w=>oldTerms.includes(w)&&newTerms.includes(w)));
  add("constructor.no-canonical-row",api.retention.new_canonical_rows===0);
  const proof=source.slice(source.indexOf(h)+h.length);
  add("composition.parent-call-once",proof.split(oldModule+"."+oldName).length===2);
  add("composition.parent-full18",proof.includes(oldModule+"."+oldName+"\n      "+args.join(" ")));
  add("composition.generic-call-once",proof.split(genericModule+"."+genericName).length===2);
  add("composition.s3-s2-s1-s",proof.includes("(columnSum s3 S3) (columnSum s2 S2)\n        (columnSum s1 S1) (columnSum s S) S3 S2 S1 S"));
  add("composition.actual-admissibility",proof.includes("hs3Adm hs2Adm hs1Adm hs3Width hs2Width hs1Width"));
  add("composition.actual-full-joins",proof.includes("hs3Join hs2Join hs1Join hSRoom hS0 hS1 hS2 hS3 hS4 hS5 hS6"));
  add("composition.room-internal",proof.includes("have hSRoom : 8 ≤ S := Nat.le_trans (by decide : 8 ≤ 22) hSLarge"));
  add("composition.sa-derived",proof.includes("simpa only [hFirstBitZero,Nat.mul_zero,Nat.add_zero] using hS1Raw"));
  add("composition.actual-guards",proof.includes("intro hbZero hcZero hdOne heOne hfZero")&&same(api.conclusion.guard,["sb=0","sc=0","sd=1","se=1","sf=0"]));
  for(const [i,value] of [10,4,6,6,13,16,8].entries())add("composition.target-cell."+i,proof.includes("have hS"+i+" : columnSum s S "+i+" = "+value));
  add("composition.sixth16",proof.includes("simpa only [heOne,Nat.mul_one,Nat.reduceAdd] using hS5Raw"));
  add("composition.high-list-third",proof.split("congrArg (fun xs : List Nat => xs.getD 3 0) hHigh").length===3);
  add("composition.high-list-fourth",proof.split("congrArg (fun xs : List Nat => xs.getD 4 0) hHigh").length===3);
  add("composition.ng-actual-b0",proof.includes("have hActualB : carry (columnSum s1 S1) (S1-3) = 0 :="));
  add("composition.ng-actual-c0",proof.includes("have hActualC : carry (columnSum s1 S1) (S1-4) = 0 :="));
  add("composition.g-actual-b",proof.includes("have hActualB : carry (columnSum s1 S1) (S1-3) = qb :="));
  add("composition.g-actual-c",proof.includes("have hActualC : carry (columnSum s1 S1) (S1-4) = qc :="));
  add("composition.g-correlation",proof.includes("_hCoefficients, _hLow, _hZD, _hZR, hCB⟩ := hG"));
  add("composition.no-reconstructed-row",!/\b(canonical_predecessor|canonicalPredecessor|obtain_canonical|subst)\b/.test(proof));
  add("conclusion.actual-carries",api.conclusion.exact_actual_cuts==="carry (columnSum s1 S1) (S1-4) ≤ carry (columnSum s1 S1) (S1-3)");
  add("conclusion.no-clock-selected",api.conclusion.first_clock_selected===false&&api.conclusion.mask_excluded===false);
  add("conclusion.mask24",api.conclusion.mask_value===24&&same(api.actual_application.target_prefix,[10,4,6,6,13,16,8]));
  for(const [row,width,time] of [["s","S",25],["s1","S1",26],["s2","S2",27],["s3","S3",28],["s4","S4",29]]){
    add("retained.time."+row,h.includes("Canonical (orbit 196 (t-"+time+")) "+row+" "+width));
  }
  for(const [row,width,out,outwidth] of [["s1","S1","s","S"],["s2","S2","s1","S1"],["s3","S3","s2","S2"],["s4","S4","s3","S3"]]){
    add("retained.width."+row,h.includes("nextWidth (columnSum "+row+" "+width+") "+width+" = "+outwidth));
    add("retained.full-join."+row,h.includes("∀ j, j < "+outwidth+" → nextColumns (columnSum "+row+" "+width+") "+width+" j = columnSum "+out+" "+outwidth+" j"));
  }
  add("closure.counts",closure.project_nodes===74&&closure.project_edges===115&&closure.nodes.length===74&&closure.edges.length===115);
  add("closure.complete-source-bodies",input.sources.length===74&&new Set(input.sources.map(s=>s.module)).size===74);
  add("closure.all72-historical-nodes-literal",same(closure.nodes.slice(0,72),parentClosure.nodes));
  add("closure.all112-historical-edges-literal",same(closure.edges.slice(0,112),parentClosure.edges));
  add("closure.old-overlays-literal",same(closure.historical_source_selection_overlays,parentClosure.inherited_source_selection_overlays));
  const modules=new Set(input.sources.map(s=>s.module));
  const actualEdges=[];
  for(const src of input.sources){
    add("source.identity."+src.module,valid(src.body,bare(src)));
    add("source.imports."+src.module,same(imports(src.body),src.imports));
    for(const dep of src.imports)if(dep.startsWith("P196")){
      if(!modules.has(dep))throw Error("missing dependency "+dep);
      actualEdges.push({from:src.module,to:dep});
    }
  }
  const sortEdges=xs=>xs.map(e=>e.from+"→"+e.to).sort();
  add("closure.all-edges-exact",same(sortEdges(actualEdges),sortEdges(closure.edges)));
  const ordered=new Map(closure.topological_build_order.map((m,i)=>[m,i]));
  add("closure.topological",ordered.size===74&&actualEdges.every(e=>ordered.get(e.to)<ordered.get(e.from)));
  add("closure.new-build-order",same(closure.selected_new_dependency_order,[genericModule,module]));
  add("closure.no-native-authority",closure.native===null&&closure.runtime_context===null&&closure.base_commit===null);
  const nf=input.known_inherited_supplier_failure;
  add("N4.peer-bytes",valid(nf.peer.body,nf.peer.identity)&&nf.peer.identity.computed_git_blob==="c246558a328032b98427304792271224d864f6f5");
  const np=JSON.parse(nf.peer.body),n4=byModule.get(nf.record.module);
  add("N4.failing-history-preserved",n4.computed_git_blob==="673f66619f52acd35fedf116da3c52bd00d17335"&&nf.record.selected_historical_source===n4.computed_git_blob);
  add("N4.repair-source-explicit",nf.record.repair_source===np.selected_repair_source&&np.selected_repair_source==="3d02955862ed2cd7ce231e2959026833ff5b79ff");
  add("N4.no-silent-rebind",nf.record.repair_not_silently_selected_here===true&&!input.sources.some(s=>s.computed_git_blob===np.selected_repair_source));
  add("N4.failed-not-accepted",nf.record.observed_original_outcome===np.original_outcome&&np.partial_ilean_is_acceptance===false&&np.post_stage_context_verified===false);
  add("N4.metadata-qualified",same(api.known_inherited_supplier_failure,nf.record)&&same(closure.known_inherited_supplier_failure,nf.record)&&nf.record.future_native_requires_explicit_effective_supplier_selection===true);
  add("inverse.counts",same(input.inverse.counts,{whole_creation_pairs:6,creation_stages:6,header_stages:2,constructor_stages:1,coefficient_stages:1,literal_open_copy:1}));
  function checkStages(pair,label){
    let f=pair.before,b=pair.after;
    for(const st of pair.stages){
      if(f.slice(st.offset,st.offset+st.find.length)!==st.find)throw Error("forward span "+label);
      f=f.slice(0,st.offset)+st.replace+f.slice(st.offset+st.find.length);
    }
    for(const st of pair.stages.slice().reverse()){
      if(b.slice(st.offset,st.offset+st.replace.length)!==st.replace)throw Error("inverse span "+label);
      b=b.slice(0,st.offset)+st.find+b.slice(st.offset+st.replace.length);
    }
    add("inverse.forward."+label,f===pair.after);add("inverse.reverse."+label,b===pair.before);
  }
  for(const pair of input.inverse.pairs){
    const f=input.files.find(f=>f.path===pair.path);
    add("inverse.file."+f.kind,f.body===pair.after&&valid(pair.after,pair.after_identity)&&pair.before===""&&valid("",pair.before_identity));
    checkStages(pair,f.kind);
  }
  checkStages(input.inverse.full_header,"full-header");
  checkStages(input.inverse.full_constructor,"full-constructor");
  checkStages(input.inverse.coefficient_preparation,"coefficient-preparation");
  add("inverse.full-headers",input.inverse.full_header.before===ph&&input.inverse.full_header.after===h);
  add("inverse.full-constructors",input.inverse.full_constructor.before===oldCtor&&input.inverse.full_constructor.after===newCtor);
  add("inverse.coefficient-selected",source.includes(input.inverse.coefficient_preparation.after));
  add("inverse.coefficient-parent",parentSource.includes(input.inverse.coefficient_preparation.before));
  const op=input.inverse.literal_opens;
  add("inverse.opens-literal",op.before===op.after&&parentSource.slice(op.donor_offset,op.donor_offset+op.before.length)===op.before&&source.slice(op.selected_offset,op.selected_offset+op.after.length)===op.after);
  add("metadata.native-null",api.native===null&&api.runtime===null&&api.base_commit===null&&api.target.native===null&&api.target.object===null);
  add("execution.no-runtime",input.execution.author_only===true&&input.execution.lean===null&&input.execution.native===null&&input.execution.provider===null&&input.execution.ref===null);
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196-original18-mask24-author-checks-v1",status:failures.length?"FAIL_SOURCE_CHECK":"PASS_SOURCE_ONLY",check_count:checks.length,failed_count:failures.length,failures,checks,selected_source:identity(source),full_audit:identity(audit),scope:api.scope,closure:{nodes:74,edges:115},known_inherited_N4_failure:true,qualification:"Exact byte, complete interface, source graph, same-witness composition and inverse checks only. No Lean execution, native acceptance, graph enumeration, provider intake or ref change.",native:null,runtime:null};
}
