"use strict";
/* Independent exact-source review; no Lean, Python, controller or provider calls. */
function verifySource35FourteenFifthPeer(I) {
  const U=new Function(I.byte_utility.raw+"\nreturn P196RawDataBytes;")();
  const checks=[],cache=new Map();
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const id=s=>{if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
  const match=(s,p)=>{const r=id(s);return r.computed_git_blob===(p.git_blob||p.computed_git_blob)&&(p.bytes===undefined||r.bytes===p.bytes)&&(p.sha256===undefined||r.sha256===p.sha256);};
  const count=(s,x)=>x===""?0:s.split(x).length-1;
  const imports=s=>Array.from(s.matchAll(/^import\s+([^\n\r]+)/gm),m=>m[1].trim()).flatMap(s=>s.split(/\s+/));
  const publics=s=>Array.from(s.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm),m=>m[1]);
  const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);return a<0||b<0?null:s.slice(a,b);};
  const binders=h=>{
    let t=h.replace(/^theorem\s+\S+/,""),p=0,out=[];
    while(p<t.length){
      while(p<t.length&&/\s/.test(t[p]))p++;
      if(t[p]!=="(")break;
      let depth=1,j=p+1;
      for(;j<t.length&&depth;j++){if(t[j]==="(")depth++;else if(t[j]===")")depth--;}
      if(depth)return null;
      const body=t.slice(p+1,j-1),colon=body.indexOf(":");
      if(colon<0)return null;
      out.push(...body.slice(0,colon).trim().split(/\s+/));p=j;
    }return out;
  };
  const conjuncts=d=>{let depth=0,n=1;for(const c of d.slice(d.indexOf(":=")+2)){if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c==="∧"&&depth===0)n++;}return n;};
  check("independent schema",I.schema==="p196-source35-fourteen-fifth-independent-input-v1"&&I.reviewer==="/root/current_gaps");
  check("fixed byte utility",id(I.byte_utility.raw).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  const fixed={index:"856c039c2afc07df5e36c2dad9bb7ac95c6a7ceb",input:"3763a246e27dcc5c95361edca173b0e9801f10e3",verifier:"fd27be617cda198370302fd9af26aee9759b74fb",checks:"bb408ab39e045eb080d12467b876c2b251e0cd07"};
  for(const [k,v] of Object.entries(fixed))check("author exact "+k,match(I.author[k].raw,I.author[k])&&id(I.author[k].raw).computed_git_blob===v);
  const A=JSON.parse(I.author.input.raw),idx=JSON.parse(I.author.index.raw),E=I.expected,files=A.files;
  const api=JSON.parse(files.api.content),types=JSON.parse(files.types.content),graph=JSON.parse(files.closure.content),support=JSON.parse(files.support.content),global=JSON.parse(files.global.content),contract=JSON.parse(files.contract.content);
  const ac=JSON.parse(I.author.checks.raw),rep=I.author.exact_executed_reproduction;
  check("author all403 PASS",ac.status==="PASS"&&ac.check_count===403&&ac.passed===403&&ac.failed===0&&ac.checks.every(x=>x.pass===true));
  check("author403 exact independent prior execution",rep.exact===true&&rep.executions===1&&rep.check_count===403&&rep.native===false&&rep.entry==="verifySource35FourteenFifth"&&match(I.author.checks.raw,rep.identity));
  check("API3/4/46",api.new_module_count===3&&api.full_endpoint_count===4&&api.total_explicit_arguments===46&&same(api.argument_counts,[14,9,10,13]));
  check("index3/4/46/38",idx.scope.modules===3&&idx.scope.endpoints===4&&idx.scope.full_arguments===46&&idx.scope.same_selected_donor_facts===38);
  check("types3/4/46",types.new_modules===3&&types.full_endpoints===4&&types.total_explicit_arguments===46&&same(types.argument_counts,[14,9,10,13]));
  check("contract3/4/46/38",contract.scope.new_modules===3&&contract.scope.full_endpoints===4&&contract.scope.total_explicit_arguments===46&&contract.scope.retained_selected_donor_facts===38);
  check("13 complete artifacts",Object.keys(files).length===13&&same(Object.keys(files).sort(),Object.keys(E.file_pins).sort()));
  for(const [k,f] of Object.entries(files)){
    check("file identity "+k,match(f.content,f)&&match(f.content,E.file_pins[k]));
    check("isolated publication path "+k,f.path.startsWith(idx.directory+"/"));
  }
  check("three fixed source pins",files.generic_source.git_blob==="33b56d8917311374d2ce15a77902f8bb61eccda6"&&files.actual_source.git_blob==="162c0e54028953aeef280994f16341b405f8f726"&&files.context_source.git_blob==="fa938f844e146c10d8a48efda000803d9eb97cfb");
  for(let n=0;n<3;n++){
    const f=files[E.new_source_keys[n]],a=files[E.new_audit_keys[n]],m=api.modules[n];
    check("selected source and audit "+n,match(f.content,m.source)&&match(a.content,m.full_audit)&&m.source_path===f.path&&m.audit_path===a.path);
    check("canonical destination "+n,m.canonical_destination==="lean/"+m.module.replace(/\./g,"/")+".lean");
    check("namespace "+n,f.content.includes("namespace "+m.module+"\n")&&f.content.includes("end "+m.module));
    check("full audit import "+n,same(imports(a.content),[m.module]));
    check("no unsupported or placeholder tactic "+n,!/\b(?:sorry|admit|axiom|native_decide|by_contra|norm_num)\b/.test(f.content.replace(/\/-[\s\S]*?-\//g,"")));
    check("source settings "+n,f.content.includes("set_option autoImplicit false")&&f.content.includes("set_option Elab.async false"));
  }
  check("complete public name enumeration",same(E.new_source_keys.flatMap(k=>publics(files[k].content)),E.public_names));
  let totalArgs=0;
  for(let n=0;n<api.endpoints.length;n++){
    const e=api.endpoints[n],t=types.endpoints[n],r=E.headers[n],s=A.source_closure_bodies[e.module],a=Object.values(files).find(x=>x.git_blob===e.audit.git_blob).content;
    const h=header(s,e.name),args=binders(h);totalArgs+=args.length;
    check("complete public header "+e.name,h===r.full_header&&h.trimEnd()===e.full_public_header);
    check("exact header delimiter "+e.name,s.includes(e.full_public_header+e.source_delimiter)&&e.source_delimiter===" := by");
    check("all caller binders "+e.name,same(args,e.explicit_arguments)&&args.length===E.scope.arities[n]&&args.length===e.explicit_argument_count);
    check("full type correspondence "+e.name,t.full_public_header===e.full_public_header&&same(t.explicit_arguments,args)&&t.header_delimiter===" := by");
    const ex="example"+e.full_public_header.slice(("theorem "+e.name).length)+" := by\n  exact "+e.fully_qualified_name+" "+args.join(" ");
    check("unspecialized full audit "+e.name,ex===e.full_imported_example&&ex===t.full_imported_example&&a.includes(ex));
    check("complete independent audit header "+e.name,a.includes(r.audit_header+":= by"));
    check("public axiom query "+e.name,a.includes("#print axioms "+e.fully_qualified_name));
    check("source/audit identities "+e.name,match(s,e.source)&&match(a,e.audit));
  }
  check("46 parsed explicit arguments",totalArgs===46);
  check("four complete imported examples",E.new_audit_keys.reduce((n,k)=>n+count(files[k].content,"\nexample\n"),0)===4);
  check("context audit donor namespace",files.context_audit.content.includes("open P196Research82.Source35OriginalRowIdentification"));

  const bodies=A.source_closure_bodies,order=graph.nodes.map(x=>x.module);
  check("source DAG13/18",Object.keys(bodies).length===13&&graph.node_count===13&&graph.edge_count===18&&graph.edges.length===18);
  check("complete source bodies",same(Object.keys(bodies).sort(),Object.keys(E.source_map).sort())&&same(order.slice().sort(),Object.keys(bodies).sort()));
  const edges=[],external=new Set();
  for(const n of graph.nodes){
    const s=bodies[n.module],imp=imports(s);
    check("DAG identity "+n.module,match(s,n.source)&&match(s,E.source_map[n.module]));
    check("DAG imports "+n.module,same(imp,n.imports));
    check("DAG canonical path "+n.module,n.canonical_path==="lean/"+n.module.replace(/\./g,"/")+".lean");
    check("DAG current authority NULL "+n.module,n.current_runtime_authority===null);
    check("DAG topological ordinal "+n.module,order[n.topological_ordinal]===n.module);
    let available=true;
    for(const dep of imp){
      if(dep==="Std")external.add(dep);
      else{edges.push({from:n.module,to:dep});available=available&&order.indexOf(dep)>=0&&order.indexOf(dep)<n.topological_ordinal;}
    }
    check("DAG available imports "+n.module,available);
  }
  check("complete project edge list",same(edges,graph.edges));
  check("only external Std",same([...external],["Std"])&&same(graph.external_toolchain_imports,["Std"]));
  check("three new graph vertices",same(graph.new_modules,api.modules.map(x=>x.module)));
  check("API complete graph pin",match(files.closure.content,api.source_closure));
  for(let i=0;i<support.copied_private_helpers.length;i++){
    const c=support.copied_private_helpers[i],donor=bodies[c.donor_module]||A.provenance_bodies[c.donor_module],dest=bodies[c.destination_module];
    check("copied helper donor "+i,typeof donor==="string"&&donor.includes(c.body)&&match(donor,c.donor_source));
    check("copied helper destination "+i,typeof dest==="string"&&dest.includes(c.body));
  }
  check("five exact helper groups",support.copied_private_helpers.length===5);
  check("no new public support definition",same(support.new_public_support_definitions,[]));
  for(const d of support.inherited_public_definitions){
    check("inherited full definition "+d.local_name,bodies[d.module].includes(d.declaration)&&id(bodies[d.module]).computed_git_blob===d.source_blob);
    check("type retains full definition "+d.local_name,types.inherited_public_definitions.some(x=>same(x,d)));
  }
  const donor=support.inherited_public_definitions.find(x=>x.local_name==="DonorNongrowingRows");
  check("38 actual donor fields",conjuncts(donor.declaration)===38);
  const foundation=bodies["P196.Foundations.LychrelDigitSums"];
  for(const t of support.foundation_public_types)check("Foundation public type "+t.name,foundation.includes(t.full_type)&&match(foundation,t.source));
  for(const t of support.supplier_public_types){
    check("supplier complete public header "+t.name,bodies[t.module].includes(t.full_public_header+" := by")&&match(bodies[t.module],t.source));
    check("actual supplier call "+t.name,E.new_source_keys.some(k=>files[k].content.includes(t.name)));
  }
  check("support/API supplier exactness",same(api.supplier_public_types,support.supplier_public_types));
  for(const [k,r] of Object.entries(A.held_supplier_audits))check("historical audit "+k,id(r.audit).computed_git_blob===r.audit_git_blob);
  const inv=A.complete_inverse;
  check("immutable full inverse",match(JSON.stringify(inv,null,2)+"\n",E.complete_inverse)&&match(JSON.stringify(inv,null,2)+"\n",A.complete_inverse_identity));
  check("inverse13/16/16",inv.pair_count===13&&inv.stage_count===16&&inv.position_count===16&&inv.pairs.length===13);
  let stageCount=0,posCount=0;const spans=[];
  for(const p of inv.pairs){
    let s=p.before,good=true;
    for(const x of p.stages){
      stageCount++;posCount+=x.positions;
      good=good&&x.before===s&&match(x.before,x.before_identity)&&match(x.after,x.after_identity);
      if(x.span){good=good&&count(s,x.span.before)===x.positions&&s.split(x.span.before).join(x.span.after)===x.after;spans.push({file:p.key,span:x.span,positions:x.positions});}
      else good=good&&x.kind==="whole_file_creation"&&x.before===""&&x.positions===1;
      s=x.after;
    }
    check("complete forward "+p.key,good&&s===p.after&&p.before===""&&match(p.before,p.initial_identity)&&match(p.after,p.final_identity)&&p.path===files[p.key].path&&p.after===files[p.key].content);
    let r=p.full_inverse.before,back=r===p.after;
    for(const x of p.full_inverse.stages){
      back=back&&x.before===r&&match(x.before,x.before_identity)&&match(x.after,x.after_identity);
      if(x.span)back=back&&count(r,x.span.before)===x.positions&&r.split(x.span.before).join(x.span.after)===x.after;
      else back=back&&x.after==="";
      r=x.after;
    }
    check("complete inverse "+p.key,back&&r===p.before&&r===p.full_inverse.after&&p.full_inverse.stages.length===p.stages.length);
  }
  check("counted16 stages16 positions",stageCount===16&&posCount===16);
  check("only three preparation spans",same(spans,E.prepublication_spans)&&spans.length===3);
  check("historical files unmodified",inv.historical_files_modified===0);

  for(const o of I.concrete_source_obligations)check("source obligation "+o.name,files[o.file].content.includes(o.literal));
  check("46 explicit source obligations",I.concrete_source_obligations.length===46);
  const raw=files.generic_source.content,actual=files.actual_source.content,context=files.context_source.content;
  check("small-width exclusion before fifth emission",raw.indexOf("have hQ6")<raw.indexOf("have heg4")&&raw.indexOf("have hV5")<raw.indexOf("have heg4"));
  check("actual9 no new age caller",!binders(header(actual,E.public_names[1])).includes("hk"));
  check("actual10 fifth premise explicit",header(actual,E.public_names[2]).includes("(h4 : columnSum r W 4 = 9 ∨ columnSum r W 4 = 10)"));
  check("entire original donor retained",context.includes("have hParts := hDonor")&&context.includes("⟨hDonor, hr4, ?_⟩"));
  check("context13 exact callers",same(binders(header(context,E.public_names[3])),["T","L","e","q","z","y","x","r","hT","hq","hDonor","hq4","he"]));
  check("selected fifth/branch not weakened",header(context,E.public_names[3]).includes("(hDonor : DonorNongrowingRows T L q z y x r 0 1 1 1)")&&header(context,E.public_names[3]).includes("(hq4 : columnSum q L 4 = 2+9*e) (he : e ≤ 1)"));
  check("original81 whole-source identity",match(A.historical_original81.source,A.historical_original81.identity)&&id(A.historical_original81.source).computed_git_blob==="58c9992013499274b0f7b8439f24f29d665c30f6");
  const oldHeader=header(A.historical_original81.source,global.original_endpoint);
  check("complete original12 type exact",oldHeader!==null&&oldHeader.trimEnd()===global.original_full_public_header&&global.original_explicit_argument_count===12&&binders(oldHeader).length===12);
  check("original12 not invoked or changed",global.original_source_modified===false&&global.original_caller_invoked_by_new_sources===false&&E.new_source_keys.every(k=>!files[k].content.includes(global.original_endpoint)));
  for(let i=0;i<I.global_scope.independently_read_callers.markers.length;i++){
    const m=I.global_scope.independently_read_callers.markers[i];
    check("original selected branch marker "+i,A.historical_original81.source.includes(m.literal)&&m.present===true);
  }
  check("global projection remains unproved",global.status==="CONDITIONAL_SELECTED_BRANCH_REDUCTION_NOT_GLOBAL_CALLER_ATTACHMENT"&&global.remaining_global_projection.includes("has not been projected")&&global.new_global_exclusion_claim===false&&global.new_occurrence_claim===false);
  check("no new first-palindrome premise",global.no_new_palindrome_or_first_hit_premise===true&&api.caller_qualification.includes("full13 selected-context"));
  check("unresolved runtime explicit",api.runtime_authority.new_native_result===null&&api.runtime_authority.new_run===null&&api.runtime_authority.new_base===null&&api.runtime_authority.new_accepted_keys===null&&api.runtime_authority.source_only_unresolved_suppliers.length===5);
  check("all future native values NULL",Object.values(contract.new_runtime).every(v=>v===null)&&Object.values(idx.future_native).every(v=>v===null));
  check("no prohibited operations",Object.entries(I.review_method).filter(([k,v])=>typeof v==="number").every(([k,v])=>v===0)&&Object.values(A.operations).every(v=>v===0)&&Object.values(contract.operations).every(v=>v===0));
  check("eight complete mathematical readings",I.mathematical_review.length===8&&I.mathematical_review.every(x=>x.section&&x.details&&x.status.startsWith("PASS_")));
  check("no scalar census or supplier reproof",I.review_method.scalar_enumeration===0&&I.review_method.no_original_math_reproof===true);
  check("explicit source-only qualification",I.limitations.length===4&&I.limitations.some(x=>x.includes("not kernel checked"))&&I.limitations.some(x=>x.includes("original full12")));
  const failed=checks.filter(c=>!c.pass);
  return {
    schema:"p196-source35-fourteen-fifth-independent-checks-v1",
    status:failed.length?"FAIL":"PASS_SOURCE_ONLY",
    check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,
    scope:{modules:3,endpoints:4,explicit_arguments:46,arities:[14,9,10,13],source_nodes:13,project_edges:18,donor_facts:38,inverse_pairs:13,inverse_stages:16,inverse_positions:16},
    source_corrections:0,
    author403:{exact_prior_execution:rep.exact,executions:rep.executions,checks_git_blob:id(I.author.checks.raw).computed_git_blob},
    qualification:"Complete independent source/interface/inverse reading and byte checks. No Lean or native result, no new census, and no automatic original full12 global projection.",
    checks
  };
}

