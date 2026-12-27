"use strict";
function verifyPrefixNineComponentSourcePeer(I,U){
  const checks=[];function c(name,ok){checks.push({name,pass:!!ok});}
  const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>stable(a)===stable(b),id=r=>r.computed_git_blob||r.git_blob;
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:id(r)});
  const hash=s=>U.rawIdentity(U.utf8Encode(s,33554432)),byteLength=s=>U.utf8Encode(s,33554432).length;
  const whole=(w,label)=>{c("whole "+label,typeof w.body==="string"&&eq(pin(hash(w.body)),pin(w.record)));return w.body;};
  const occurrences=(s,p)=>p.length?s.split(p).length-1:0;
  function method(src,name,indent=4){const m=new RegExp("^"+" ".repeat(indent)+"def "+name+"\\(","m").exec(src);if(!m)throw Error("Missing actual definition "+name);const p=src.indexOf("\n",m.index)+1;const next=new RegExp("^ {0,"+indent+"}(?:class|def)\\s","m").exec(src.slice(p));return src.slice(m.index,next?p+next.index:src.length);}
  function has(src,label,parts){const s=src.replace(/\s+/g," ");for(const p of parts)c(label+" :: "+p,s.includes(p.replace(/\s+/g," ")));}
  function ordered(src,label,parts){let last=-1;for(const p of parts){const at=src.indexOf(p,last+1);c(label+" :: "+p,at>last);last=at;}}
  whole(I.utility,"utility");c("literal utility",id(I.utility.record)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const inv=JSON.parse(whole(I.inverse,"complete original inverse"));
  c("exact full inverse",id(I.inverse.record)==="c1f02dc12772d11cc5fa0120564130f0668e52a6");
  const P=inv.pool;for(const[g,w]of Object.entries(P)){const r=hash(w.body);c("pooled whole source "+g,r.computed_git_blob===g&&eq(pin(r),pin(w.record)));}
  c("complete51 body pool",Object.keys(P).length===51);
  const body=r=>{const g=typeof r==="string"?r:id(r);if(!P[g])throw Error("Missing complete source "+g);return P[g].body;};
  const pins={controller:"714eb79bcd6438b1aff8f230c2793a0b723431e0",scope:"435deef41835354427d9a2412f093e309d5006c5",inactive:"44f8d72e75c1d494155c6a8085d444ca4ad36ddd"};
  for(const[k,g]of Object.entries(pins))c("selected "+k,id(I.selected[k])===g);
  const H=body(pins.controller),S=JSON.parse(body(pins.scope)),B=JSON.parse(body(pins.inactive));
  const oldH=body("ae5d5a23e1df193565b47ec310d34a13a94be195"),oldS=JSON.parse(body("b120f15bda6d9932810b464267798d1a4153037b"));
  const O=JSON.parse(whole(I.output_contract,"output contract")),IC=JSON.parse(whole(I.input_contract,"input contract")),API=JSON.parse(whole(I.api,"full API")),R=JSON.parse(whole(I.reconciliation,"statement reconciliation"));
  for(const k of ["construction_source","reconciliation_source","accounting_source","accounting","old_output_contract"])whole(I[k],k+" preserved uninvoked");
  let stages=0,positions=0,mutations=0,literal=0;
  for(const pair of inv.pairs){
    const before=body(pair.before_record),after=body(pair.after_record);let work=before;
    c("pair before "+pair.path,eq(pin(hash(before)),pin(pair.before_record)));
    c("pair after "+pair.path,eq(pin(hash(after)),pin(pair.after_record)));
    if(pair.kind==="LITERAL_COPY"){literal++;c("literal pair "+pair.path,before===after&&pair.stages.length===0);}else mutations++;
    for(const st of pair.stages){
      stages++;c("stage whole before "+pair.path+" "+st.label,eq(pin(hash(work)),pin(st.before_record)));
      const ps=[...st.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);positions+=ps.length;
      c("nonoverlapping position ranges "+pair.path+" "+st.label,ps.every((p,j)=>Number.isSafeInteger(p.offset_utf16)&&p.offset_utf16>=0&&p.offset_utf16+p.before.length<=work.length&&(!j||p.offset_utf16>=ps[j-1].offset_utf16+ps[j-1].before.length)));
      for(const p of ps){c("UTF8 offset "+pair.path+" "+st.label+" "+p.offset_utf16,byteLength(work.slice(0,p.offset_utf16))===p.offset_utf8);c("exact forward span "+pair.path+" "+st.label+" "+p.offset_utf16,work.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before);}
      for(const p of ps.slice().reverse())work=work.slice(0,p.offset_utf16)+p.after+work.slice(p.offset_utf16+p.before.length);
      c("stage whole after "+pair.path+" "+st.label,eq(pin(hash(work)),pin(st.after_record)));
    }
    c("whole forward "+pair.path,work===after);
    for(const st of pair.stages.slice().reverse()){
      const ps=[...st.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);let d16=0,d8=0;
      const reverse=ps.map(p=>{const q={...p,reverse16:p.offset_utf16+d16,reverse8:p.offset_utf8+d8};d16+=p.after.length-p.before.length;d8+=byteLength(p.after)-byteLength(p.before);return q;});
      for(const p of reverse){c("reverse UTF8 offset "+pair.path+" "+st.label+" "+p.reverse16,byteLength(work.slice(0,p.reverse16))===p.reverse8);c("exact reverse span "+pair.path+" "+st.label+" "+p.reverse16,work.slice(p.reverse16,p.reverse16+p.after.length)===p.after);}
      for(const p of reverse.reverse())work=work.slice(0,p.reverse16)+p.before+work.slice(p.reverse16+p.after.length);
      c("stage whole restored "+pair.path+" "+st.label,eq(pin(hash(work)),pin(st.before_record)));
    }
    c("whole inverse "+pair.path,work===before);
  }
  c("complete30/46/62 inverse",inv.pairs.length===30&&stages===46&&positions===62);
  c("five mutations25 literal copies",mutations===5&&literal===25);
  c("selected30 and preserved32",inv.selected_runtime.length===30&&inv.preserved_old_runtime.length===32);
  const selectedMap=Object.fromEntries(inv.selected_runtime.map(r=>[r.path,pin(r.record)]));
  c("30 unique runtime paths",Object.keys(selectedMap).length===30);
  for(const r of inv.selected_runtime)c("selected runtime record "+r.path,eq(pin(hash(body(r.record))),pin(r.record)));
  for(const r of inv.preserved_old_runtime)c("complete old runtime retained "+r.relative_path,eq(pin(hash(body(r))),pin(r)));
  for(const r of S.helpers.concat(S.authority_files))c("helper and authority path "+r.path,eq(selectedMap[r.path],pin(r.record)));
  c("all20 source and audit files",S.fixed_input_files.length===20);
  for(const r of S.fixed_input_files)c("fixed source map "+r.path,eq(selectedMap[r.path],pin(r)));
  c("no source or audit edits",I.scope_qualification.source_edits===0&&I.scope_qualification.audit_edits===0&&S.source_control.mathematical_source_changes===0&&S.source_control.audit_source_changes===0);
  c("literal standard helper identities",id(S.helpers[0].record)==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&id(S.helpers[1].record)==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  c("same runtime and finite base limits",eq(S.runtime,oldS.runtime)&&eq(S.limits,oldS.limits));


  const T=S.targets,nums=[[6,3,7,6,6,7],[6,6,7],[10,4,2],[6],[7,7,8,8],[5,7],[8],[5,5,6],[6],[5,7,15]];
  const expectedNames=["Scalar","Profiles","Double","DoubleProfiles","Actual","GroupThreeUNineFuture","GroupThreeShortCarryBridge","GroupThreeEightPrefixBackZeroFuture","GroupThreeNinePrefixBackOneFuture","GroupThreeNineColumnFExclusion"].map(x=>"P196.Direct196Nongrowth."+x);
  c("exact10 selected modules",eq(T.map(r=>r.module),expectedNames));
  c("full27 arity vectors",eq(T.map(r=>r.full_statements.map(f=>f.explicit_arguments)),nums));
  const count={fresh_modules:10,new_full_endpoints:27,explicit_arguments:175,source_compiles:10,same_object_replays:10,full_audit_files:10,native_stages:30,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:20,initial_context_objects:1,initial_context_files:22,final_context_objects:11,final_context_files:32,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:175,supplemental_explicit_arguments:0,full_audit_examples:27,fresh_context_modules:5,fresh_context_endpoints:17,fresh_context_arguments:106,fresh_target_modules:5,fresh_target_endpoints:10,fresh_target_arguments:69,semantic_modules_including_foundation:11};
  c("entire counts exact",eq(S.counts,count));c("output count agreement",eq(O.counts,count));
  const D=S.dependency_closure,F=S.foundation;
  const handoff=JSON.parse(body(S.source_control.handoff_record)),cmp=JSON.parse(body(S.source_control.full_header_comparison));
  const owner=handoff.preexisting_context.concat(handoff.modules),ownerMap=Object.fromEntries(owner.map(r=>[r.module,r]));
  c("exact literal owner handoff",id(S.source_control.handoff_record)==="1e9f3527946a70d62eb52fe527615c2057b8675a"&&handoff.schema==="p196-nine-column-f-literal-native-handoff-v1");
  c("owner remains source only",handoff.status==="SOURCE_ONLY_UNCOMPILED_CURRENT_EXECUTION_BINDINGS_UNBOUND");
  c("owner10 unique",owner.length===10&&Object.keys(ownerMap).length===10);
  c("copy-only one Foundation",id(F.source)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&id(F.object)==="63f80c5d3211e3835241337b7622593246519fb3"&&Object.keys(S.foundation_context).length===2);
  c("strict Foundation context table",eq(S.foundation_context,{[F.context_source]:F.source,[F.context_object]:F.object}));
  c("eleven semantic nodes exact",eq(D.nodes,[F.module,...expectedNames]));
  c("owner native ordering",eq(D.native_topological_order,handoff.topological_import_order)&&eq(D.native_topological_order,D.nodes));
  c("five context/five target order",eq(D.new_context_modules,expectedNames.slice(0,5))&&eq(D.new_target_modules,expectedNames.slice(5)));
  c("no accepted context restoration",D.old_native_stages===0&&D.old_project_modules_installed===1&&D.other24_parent_objects_installed===0&&D.unbound_context_objects_restored===0);
  c("one1200 group zero prior",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
  c("finite strict native controls",S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.one_cpu===true&&S.limits.default_stack_unchanged===true&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3&&S.limits.compiler_version_wall_seconds===30);
  c("no component acquisition or ledger",S.provider_requests_by_component===0&&S.accepted_prefix_native_runs===0&&S.canonical_ledger_written===false&&S.infrastructure.length===0);
  c("exact permitted axioms",eq(S.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
  const seen=new Set([F.module]),edges=[],runtimeEdges=[],allEndpoints=[],initial=[F.context_source,F.context_object],objects=[F.context_object];
  let forall=0,total=0;
  const lines=(s,re)=>[...s.matchAll(re)].map(m=>m[1]);
  for(let j=0;j<T.length;j++){
    const r=T[j],o=ownerMap[r.module],src=body(r.source),aud=body(r.audit),lab=r.module;
    c("owner whole source "+lab,src===o.source.raw);c("owner whole full audit "+lab,aud===o.imported_audit.raw);
    c("complete reconciliation "+lab,eq(Object.fromEntries(Object.entries(r).filter(([k])=>k!=="source_authority")),R.rows[j]));
    const ai=API.full_interfaces[j];c("API whole statement/source/import projection "+lab,eq(ai,{module:r.module,source:r.source,audit:r.audit,closure_role:r.closure_role,full_statements:r.full_statements,imports:r.imports}));
    c("no source native acceptance "+lab,r.classification==="NEW_SOURCE"&&r.source_native_acceptance===null&&r.prior_native_attempts===0&&r.source_authority.current_native_acceptance===null);
    c("context/target role "+lab,r.closure_role===(j<5?"PREEXISTING_SOURCE_CURRENT_OBJECT_UNBOUND":"PREFIX_NINE_TARGET_SOURCE"));
    c("source imports whole "+lab,eq(lines(src,/^import (\S+)$/gm),r.imports));c("full imported audit target "+lab,eq(lines(aud,/^import (\S+)$/gm),[r.module]));
    for(const imp of r.imports){if(imp==="Std")runtimeEdges.push({from:r.module,to:imp,relative_path:"runtime/toolchain/lib/lean/Std.olean"});else{c("earlier dependency "+lab+" -> "+imp,seen.has(imp));edges.push({from:r.module,to:imp});}}
    c("exact source query list "+lab,eq(lines(src,/^#print axioms (\S+)$/gm),r.source_print_names));
    c("exact audit qualified query list "+lab,eq(lines(aud,/^#print axioms (\S+)$/gm),r.audit_axiom_endpoints));
    c("all full endpoints queried "+lab,eq(r.endpoints,r.source_axiom_endpoints)&&eq(r.endpoints,r.audit_axiom_endpoints)&&r.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED");
    c("full example count "+lab,[...aud.matchAll(/^example(?:\s|$)/gm)].length===r.audit_examples&&r.audit_examples===r.full_statements.length&&eq(r.audit_example_arities,nums[j]));
    c("no supplemental source claim "+lab,r.supplemental_statements.length===0&&r.supplemental_explicit_arguments===0);
    c("full owner endpoint list "+lab,eq(o.endpoints.map(e=>e.qualified_name||e.name),r.endpoints));
    for(let k=0;k<r.full_statements.length;k++){
      const f=r.full_statements[k],oe=o.endpoints[k],key=lab+" :: "+f.endpoint;
      total+=f.explicit_arguments;allEndpoints.push(f.endpoint);
      c("public exact header "+key,occurrences(src,f.public_header+f.public_header_delimiter)===1);
      c("full audit exact block "+key,occurrences(aud,f.full_block)===1);
      c("full audit header and call "+key,occurrences(aud,f.full_header+f.header_delimiter)===1&&occurrences(aud,f.full_call)===1);
      c("owner full binder projection "+key,f.public_header===oe.header.trimEnd()&&eq(f.argument_names,oe.arguments)&&f.explicit_arguments===oe.arity&&f.return_type===oe.return_type);
      c("complete explicit binder count "+key,f.explicit_arguments===f.arguments.length&&eq(f.arguments.map(a=>a.name),f.argument_names)&&f.audit_git_blob===id(r.audit)&&f.endpoint===r.endpoints[k]);
      if(f.full_type_form==="EXPLICIT_FORALL_WHOLE_THEOREM"){forall++;c("whole forall typed application "+key,j===7&&f.full_call.includes("@"+f.endpoint)&&f.full_header.includes("∀"));}
      else c("fully applied local binders "+key,f.full_type_form==="EXPLICIT_LOCAL_BINDERS_FULL_APPLICATION"&&f.full_call==="exact "+f.endpoint+" "+f.argument_names.join(" "));
    }
    c("complete row arity "+lab,r.primary_explicit_arguments===nums[j].reduce((a,b)=>a+b,0)&&r.audit_explicit_arguments===r.primary_explicit_arguments);
    c("matching context paths "+lab,r.context_source===r.module.replace(/\./g,"/")+".lean"&&r.context_object===r.module.replace(/\./g,"/")+".olean");
    initial.push(r.context_source,r.context_audit);objects.push(r.context_object);seen.add(r.module);
  }
  c("all27 endpoints unique175 arguments",allEndpoints.length===27&&new Set(allEndpoints).size===27&&total===175&&forall===3);
  c("source-exact DAG edges",eq(edges,D.edges)&&eq(runtimeEdges,D.runtime_imports));
  c("initial1/22 path set exact",eq(initial,D.initial_context_paths)&&new Set(initial).size===22);
  c("final11 object paths exact",eq(objects,D.final_object_paths)&&new Set(objects).size===11);
  c("final11/32 no unintended extra source",new Set([...initial,...objects]).size===32);
  const old15=cmp.old_core.endpoints.at(-1),new15=cmp.new_core.endpoints.at(-1),last=T[9].full_statements.at(-1);
  c("source comparison exact new core",eq(cmp.new_core,handoff.modules.at(-1)));
  c("same full15 argument order",old15.arity===15&&new15.arity===15&&eq(old15.arguments,new15.arguments)&&eq(new15.arguments,["t","W","cut","f","ht","hf","hRoom","h0","h1","h2","h3","h4","h5","hNine","hPal"]));
  c("same full15 binder groups",eq(old15.binder_groups,new15.binder_groups));
  c("only selected conditional bound and name",old15.header.replace("actual_precenter_six_palindrome_cut_lt_thirteen","actual_precenter_six_palindrome_cut_lt_nine").replace("cut < 13","cut < 9")===new15.header&&last.public_header===new15.header.trimEnd()&&last.return_type==="cut < 9");
  c("old detailed intermediate non-equivalence explicit",I.scope_qualification.old_detailed_intermediates_not_all_restated===true&&S.source_control.no_existing_context_object_equivalence_claim===true&&S.source_control.superseded_for_this_queue.qualification.includes("does not restate every old detailed intermediate theorem"));
  c("old proofs and source reviews reused only",S.source_control.author_and_peer_reviews_reused===true&&S.source_control.old_review_or_proof_reexecutions===0&&S.source_control.excluded_modules.length===5);
  const expectedRaw=[],plan=[];let no=0;
  for(const r of T)for(const kind of ["compile","replay","audit"]){const name=String(++no).padStart(2,"0")+"-"+kind;for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+name+"/"+leaf);expectedRaw.push("stage-inputs/"+name+".json","stage-results/"+name+".json");plan.push({name,module:r.module,closure_role:r.closure_role,kind,classification:"NEW_SOURCE",direct_imports:r.imports,full_statements:kind==="audit"?r.full_statements:null});}
  for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+n+"/"+leaf);expectedRaw.push(n+".json");}
  expectedRaw.push("prefix-nine-foundation-validation.json","prefix-nine-complete-closure-acceptance.json","attempt-result.json");
  c("exact193 success original bijection",expectedRaw.length===193&&new Set(expectedRaw).size===193&&eq(O.full_success_raw_members,expectedRaw)&&O.full_success_raw_count===193);
  c("30 literal serial stages",eq(O.stage_plan,plan)&&O.compiler_observations===2);
  c("output strict epochs",eq(O.context_epochs,{copied:{objects:1,files:2},initial:{objects:1,files:22},final:{objects:11,files:32}}));
  c("output costs exact",eq(O.native_group_caps,S.native_group_caps)&&eq(O.prior_native_costs,S.prior_native_costs)&&eq(O.limits,S.limits)&&eq(O.exporter_limits,S.exporter_limits));
  c("bounded original exporter193",S.exporter_limits.raw_export_max_files===193&&S.exporter_limits.raw_export_chunk_bytes===32768&&S.output_contract.success_raw_members===193);
  c("outer2 distinct and unbound",eq(O.future_outer.required_separate_originals,["current component binding","current Foundation-copy receipt"])&&O.future_outer.no_outer_host_authored===true&&["controller","spec","current_binding_export_schema","current_binding_export_prefix","current_binding_transfer_ids"].every(k=>O.future_outer[k]===null));
  c("exact direct input3",eq(IC.exact_direct_files.map(r=>r.relative_path),["foundation-context/"+F.context_source,"foundation-context/"+F.context_object,"foundation-copy.original.json"])&&eq(pin(IC.exact_direct_files[0].record),pin(F.source))&&eq(pin(IC.exact_direct_files[1].record),pin(F.object))&&IC.exact_direct_files[2].record===null);
  c("copy must remain genuine",IC.current_copy.never_synthesized===true&&IC.current_copy.current_whole_body===null&&IC.current_copy.current_record===null);
  c("copy exact approved Foundation pair",eq(IC.current_copy.required_fields.copied_files,S.foundation_context)&&eq(pin(IC.current_copy.required_fields.compact_record),pin(S.foundation_authority.compact_record))&&IC.current_copy.required_fields.runtime_manifest_sha256===S.runtime.manifest_sha256);
  c("no old context imported",IC.no_preexisting_five_context_object_restoration===true&&IC.no_old25_or31_context_import===true&&IC.no_outer_host_or_activation_created===true);
  c("scope future authority null",["future_current_execution","future_carrier_authority","future_foundation_copy","future_current_context_authority"].every(k=>S[k]===null)&&D.current_context_authority===null);
  c("contract future data null",[IC.current_context_authority,IC.current_execution,IC.current_carrier_authority,O.current_output,O.current_execution,O.current_carrier,O.current_foundation_copy,API.current_context_authority,API.current_execution,API.current_native_acceptance].every(x=>x===null));
  c("inactive exact selected pins",eq(pin(B.controller_record),pin(I.selected.controller))&&eq(pin(B.scope_record),pin(I.selected.scope))&&eq(B.foundation_authority,S.foundation_authority.record));
  c("inactive state and mode",B.schema==="p196-prefix-nine-complete-closure-run-binding-v1"&&B.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&B.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_FIVE_TARGETS");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"])c("unbound current "+k,B[k]===null);
  c("zero selected prior and accepted work",B.provider_requests_by_component===0&&B.accepted_dependency_native_runs===0&&B.current_native_prior_attempts===0);


  const loadSpec=method(H,"load_spec",0),binding=method(H,"check_binding",0),init=method(H,"__init__"),budget=method(H,"remaining"),prepare=method(H,"prepare"),run=method(H,"run"),close=method(H,"close_receipt"),main=method(H,"main",0);
  has(loadSpec,"frozen scope/source/resource gate",[
    'g.read_pinned(HERE, "scope.json", SPEC, 2 * 1024 * 1024, {})',
    'spec["counts"] == COUNTS','spec["infrastructure"] == []',
    'spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}',
    'spec["prior_native_costs"] == {"attempts": 0, "wall_seconds": 0, "cpu_seconds": 0}',
    'spec["exporter_limits"]["raw_export_max_files"] == 193',
    'spec["future_current_execution"] is None and spec["future_carrier_authority"] is None',
    'spec["future_foundation_copy"] is None and spec["future_current_context_authority"] is None'
  ]);
  has(binding,"genuine current external binding",[
    'binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_PREFIX_NINE_CLOSURE"',
    'binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_FIVE_TARGETS"',
    'for key in ("source_commit", "base_commit", "root_input_review", "current_host_source_review")',
    're.fullmatch("[0-9a-f]{40}", binding[key])',
    'type(binding.get("run_id")) is int and binding["run_id"] > 0',
    'type(binding.get("job_id")) is int and binding["job_id"] > 0',
    'type(binding.get("attempt")) is int and binding["attempt"] == 1',
    'os.environ.get("GITHUB_REPOSITORY") == spec["repository"]',
    'os.environ.get("GITHUB_SHA") == binding["source_commit"]',
    'os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])',
    'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
    'os.environ.get("GITHUB_WORKFLOW") == binding["workflow_name"]',
    'os.environ.get("GITHUB_JOB") == binding["job_name"]',
    'valid_pin(binding.get("scope_record"), "current selected scope") == SPEC',
    '0 < carrier["bytes"] <= spec["limits"]["carrier_max_bytes"]',
    'valid_pin(binding.get("foundation_copy_receipt_record"), "genuine current Foundation copy receipt")',
    'Path(binding[key]).is_absolute()',
    'binding["accepted_dependency_native_runs"] == 0',
    'binding["current_native_prior_attempts"] == 0'
  ]);
  ordered(init,"binding before native superclass",["check_binding(binding, spec)",'g.WORK_NAME = spec["paths"]["work_directory"]',"super().__init__(spec, spec_raw, binding, binding_raw)"]);
  has(budget,"one cumulative group without stage reset",[
    "wall, cpu = super().remaining()",
    'wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))',
    'cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))',
    'require(wall > 0,','require(cpu >= 1,'
  ]);
  c("no component reset of inherited start",!H.includes("self.started =")&&!H.includes("self.cpu_start ="));
  has(prepare,"original authorities and source agreement",[
    'for row in s["authority_files"]',
    'raw = g.read_pinned(HERE, row["path"], row["record"], row["record"]["bytes"], self.protected_inputs)',
    'root["retained_context"] == peer["final60_context"]',
    'len(root["retained_context"]) == 60',
    'len(peer["final25_objects"]) == 25',
    'pin(peer["final25_objects"][f["module"]]) == pin(f["object"])',
    'root["canonical_ledger_written"] is False',
    'old15["arity"] == new15["arity"] == 15',
    'old15["arguments"] == new15["arguments"]',
    'require(exact_paths(self.inputs) == expected_inputs',
    'copy["schema"] == "p196-prefix-nine-complete-closure-foundation-copy-v1"',
    'copy[key] == b[key]',
    'pin(copy["current_carrier_record"]) == pin(b["current_carrier_record"])',
    'pin(copy["compact_record"]) == pin(s["foundation_authority"]["compact_record"])',
    'copy["copied_files"] == s["foundation_context"]',
    'copy["current_carrier_fully_authenticated"] is True',
    'copy["compact_fully_authenticated"] is True',
    'copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2',
    'copy["other_parent_project_objects_installed"] == 0',
    'copy["accepted_dependency_compiles"] == 0',
    'copy["accepted_dependency_replays"] == 0',
    'copy["native_processes_by_reader"] == 0',
    'self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)), carrier.name)',
    'g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current carrier")',
    'self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)',
    'len(self.objects) == 1 and len(self.context_fixed) == 1',
    'g.read_pinned(HERE, s["paths"]["controller"], b["controller_record"]',
    'source_text == original["source"]["raw"] and audit_text == expected_audit',
    'row["source_axiom_endpoints"] == row["endpoints"] == row["audit_axiom_endpoints"]',
    'row["supplemental_statements"] == [] and row["module"] not in self.objects',
    'len(initial) == 22 and len(self.objects) == 1',
    'self.protected_unchanged(full=True)','self.remaining()',
    'self.export("required", "prefix-nine-foundation-validation.json")'
  ]);
  c("prepare does not run accepted binaries",!prepare.includes("self.stage(")&&!prepare.includes("self.process(")&&!prepare.includes("subprocess"));
  ordered(prepare,"authenticated copy before installing Foundation",[
    'require(exact_paths(self.inputs) == expected_inputs',
    'copy_raw = g.read_pinned',
    'self.foundation_copy_record = g.byte_identity(copy_raw)',
    'g.require_identity(self.carrier_record, b["current_carrier_record"]',
    'g.runtime_inventory(s, self.runtime)',
    'installed = self.install(relative, raw)',
    'self.parent_snapshot = self.context_snapshot()',
    'for row in s["targets"]:',
    'initial = self.context_snapshot()',
    'self.export("required", "prefix-nine-foundation-validation.json")'
  ]);
  ordered(run,"serial triples then full batch finalization",[
    'self.prepare()','self.observed_compiler("before-native")',
    'for row in self.scope["targets"]:',
    'for kind in ("compile", "replay", "audit"):',
    'observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")',
    'self.export("stage", name)',
    'require(observations["compile"] == observations["audit"]',
    'self.accepted[row["module"]] =',
    'self.observed_compiler("after-native")',
    'self.protected_unchanged(full=True)',
    'require(len(self.accepted) == 10',
    'self.remaining()',
    'g.write_json(self.evidence / "prefix-nine-complete-closure-acceptance.json", receipt)'
  ]);
  has(run,"literal acceptance checks",[
    'len(self.objects) == 11 and len(final) == 32',
    'len(self.stage_records) == 30 and all(r["status"] == "PASS" for r in self.stage_records)',
    'all(self.objects[m] == old for m, old in self.parent_objects.items())',
    'all(final[p] == old for p, old in self.parent_snapshot.items())',
    'not self.export_errors and not self.raw_exporter.missing_members',
    '"fresh_module_count": 10, "fresh_full_endpoint_count": 27',
    '"fresh_explicit_arguments": 175',
    '"context_module_count": 5, "context_full_endpoint_count": 17, "context_explicit_arguments": 106',
    '"target_module_count": 5, "target_full_endpoint_count": 10, "target_explicit_arguments": 69',
    '"retained_prefix_recompilations": 0, "retained_prefix_replays": 0',
    '"retained_prefix_audit_reruns": 0',
    '"canonical_replay_key": None, "canonical_ledger_written": False',
    '"canonical_ledger_entries_added": 0, "trace_synthesized": False'
  ]);
  has(close,"partial failure stays diagnostic",[
    '"status": self.status if failure is None else "FAILED_NO_FULL_PREFIX_NINE_CLOSURE_ACCEPTANCE"',
    '"present_fresh_objects": partial, "partial_object_presence_is_not_acceptance": True',
    '"completed_prefix_requires_separate_root_and_peer_admission": failure is not None',
    '"completed_stage_records": self.stage_records, "accepted_fresh_modules": self.accepted',
    'self.export("required", "attempt-result.json")',
    'summary = self.raw_exporter.collect_existing()',
    'if failure is None:',
    'len(self.raw_exporter.completed) == 193'
  ]);
  ordered(main,"main frozen binding and evidence",["spec, spec_raw = load_spec()","check_binding(binding, spec)","gate = PrefixNineCompleteClosure(spec, spec_raw, binding, binding_raw)",'g.write_new(gate.evidence / "binding.root.original.json", binding_raw, True)',"gate.run()","gate.close_receipt(failure)"]);
  const E=body("c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  const es=method(E,"stage"),ed=method(E,"direct_dependencies"),ep=method(E,"process"),er=method(E,"remaining"),ec=method(E,"compiler_observation"),ei=method(E,"__init__"),eu=method(E,"protected_unchanged");
  has(E,"literal strict flags",['FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]']);
  has(ed,"prior dependency full acceptance",['require(module in self.objects','require(fresh is None or module in self.accepted','result[module] = self.objects[module]']);
  has(es,"same object and epoch invariance",[
    'require(module not in self.objects','self.process(name, command, cap)',
    'all(after[p] == before[p] for p in before)',
    'observed_axioms(stdout + b"\\n" + stderr, expected_prints, self.scope["allowed_axioms"])',
    'require(after == before, "Imported audit changed objects or source bytes")',
    'require(after == before, "Official replay changed its object or imports")',
    'require(integrity_error is None, "Native stage rejected: " + name)'
  ]);
  has(ep,"strict process resource enforcement",[
    'wall, cpu = self.remaining()','timeout = min(wall, stage_limit)',
    'preexec_fn=lambda: self.child_limits(cpu, inherited_mask)',
    'deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]',
    'passed = returncode == 0 and complete and failure is None and not warning and not residual_group',
    'require(passed, "Native process failed; exact raw/partial streams are retained: " + name)'
  ]);
  has(er,"cumulative original engine counters",['time.monotonic() - self.started','used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime']);
  has(ei,"isolated context and exact R95 environment",[
    'self.inputs = root_directory(binding["input_root"])',
    'self.runtime = root_directory(binding["runtime_root"])',
    'self.work = self.tmp / WORK_NAME','self.context = self.work / "context"',
    '"LEAN_PATH": str(self.context)',
    '"LEAN_SYSROOT": str(self.runtime / "runtime/toolchain")',
    '"LC_ALL": "C", "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1"'
  ]);
  has(ec,"compiler both stdout identity and original process",[
    'command = [str(self.lean), "--version"]',
    'self.limits["compiler_version_wall_seconds"]',
    'stdout.decode("utf-8", errors="strict").strip() == self.scope["runtime"]["expected_version"]',
    'self.compiler_records[phase] = rec'
  ]);
  has(eu,"whole carrier/runtime protection",[
    'if self.carrier_path is not None:',
    'file_record(self.carrier_path, old["bytes"]) == old',
    'runtime_inventory(self.scope, self.runtime, full, self.runtime_records)',
    'require(now == self.runtime_records'
  ]);
  c("no overridden frozen process/stage/runtime methods",!/^    def (stage|process|direct_dependencies|compiler_observation|protected_unchanged|child_limits|context_snapshot)\(/m.test(H));
  c("no provider or native invocation by source checker",typeof I==="object"&&typeof U.rawIdentity==="function");
  const failed=checks.filter(x=>!x.pass).map(x=>x.name);
  return {schema:"p196-prefix-nine-independent-component-source-checks-v1",status:failed.length?"BLOCKED_SOURCE_CHECK_FINDINGS":"PASS_INDEPENDENT_SOURCE_ONLY",selected:pins,check_count:checks.length,passed:checks.length-failed.length,failed,checks,
    scope:{fresh_modules:10,endpoints:27,arguments:175,stages:30,raw_success_originals:193,separate_future_host_originals:2,copied_context:[1,2],initial_context:[1,22],final_context:[11,32],group_wall:1200,group_cpu:1200,prior:{attempts:0,wall_seconds:0,cpu_seconds:0}},
    preserved_inverse:{pairs:inv.pairs.length,stages,positions,pool:Object.keys(P).length},
    current_execution:null,current_carrier:null,current_foundation_copy:null,native_acceptance:null,
    qualification:"Source and immutable-interface review only. No current original output or fixture was supplied. Existing mathematical source reviews are reused without reproof. Old auxiliary intermediate conclusions are not claimed equivalent.",
    operations:{this_source_checker_invocations:1,author1840_invocations:0,older_source_or_proof_gates:0,native:0,actual_verifiers:0,decoders:0,fixtures:0,provider_or_original_requests:0,ref_mutations:0}};
}
