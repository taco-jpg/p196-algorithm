function foundation177InverseChecks(I,U,req,eq,pin,get){
 const V=I.inverse,body=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 req(eq(pin(body(JSON.stringify(V,null,2)+"\n")),pin(I.inverse_record)),"complete inverse whole byte identity");
 req(V.pairs.length===29&&V.counts.pairs===29,"29 full runtime inverse pairs");
 let count=0,positions=0;
 for(const p of V.pairs){
  let current=get(p.before);
  for(const stage of p.stages){
   const after=get(stage.after);count++;req(current===get(stage.before),p.path+" stage-before "+stage.label);
   let next=current;
   for(const s of stage.spans){
    positions++;
    req(current.slice(s.before_char,s.before_char+s.before.length)===s.before&&after.slice(s.after_char,s.after_char+s.after.length)===s.after,p.path+" exact span "+s.before_char);
    req(U.utf8Encode(current.slice(0,s.before_char),33554432).length===s.before_utf8&&U.utf8Encode(after.slice(0,s.after_char),33554432).length===s.after_utf8,p.path+" UTF8 coordinates "+s.before_char);
   }
   for(const s of [...stage.spans].sort((a,b)=>b.before_char-a.before_char))next=next.slice(0,s.before_char)+s.after+next.slice(s.before_char+s.before.length);
   req(next===after,p.path+" forward "+stage.label);
   let reverse=after;for(const s of [...stage.spans].sort((a,b)=>b.after_char-a.after_char))reverse=reverse.slice(0,s.after_char)+s.before+reverse.slice(s.after_char+s.after.length);
   req(reverse===current,p.path+" reverse "+stage.label);current=after;
  }
  req(current===get(p.after),p.path+" final whole body");
 }
 req(count===40&&positions===55&&V.counts.stages===count&&V.counts.positions===positions,"complete40-stage55-position inverse census");
 req(V.counts.complete_bodies===Object.keys(V.body_pool).length,"complete body pool census");
 const runtime=Object.fromEntries(I.runtime_manifest.map(r=>[r.path,r.record]));
 req(I.runtime_manifest.length===29&&Object.keys(runtime).length===29,"runtime29 bijection");
 for(const p of V.pairs)req(runtime[p.path]&&eq(pin(runtime[p.path]),pin(p.after)),"runtime/inverse join "+p.path);
 req(V.source_math_changes===0&&V.audit_math_changes===0&&V.old_gate_replays===0,"no proof edits or old source gate replay");
 return runtime;
}

function foundation177InterfaceChecks(I,U,req,eq,pin,get,S){
 const H=JSON.parse(get(I.originals.handoff)),W=JSON.parse(get(I.originals.witness_metadata)),WI=JSON.parse(get(I.originals.witness_index)),MD=JSON.parse(get(S.source_control.target_metadata_record));
 const original=[...H.modules,MD.witness_original],arities=[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]];
 const names=["OlderHighAdjacentBounds","GrowingMatchedNineZeroRay","NongrowingNineColumn","HighSeventeenDoubleZeroMatchedFollowing","ThreeGrowingNineSmallFollowing","RelaxedNinePrefixOneWitness"].map(n=>"P196.Direct196Nongrowth."+n);
 req(eq(S.targets.map(r=>r.module),names)&&eq(S.targets.map(r=>r.audit_example_arities),arities),"exact six-module order/full arities, witness last");
 req(I.originals.handoff.computed_git_blob==="58ab5948bcbe633fc32710d114a205a30e45b6f9"&&H.schema==="p196-foundation-full177-proposed-v2"&&H.status==="PROPOSED_SOURCE_ONLY_UNCOMPILED_NOT_SELECTED","original177 handoff unchanged");
 req(H.scope.fresh_modules===5&&H.scope.public_endpoints===10&&H.scope.explicit_arguments===177&&H.scope.strict_stages===15,"original177 five-module scope preserved");
 req(Object.values(H.native_bindings).every(v=>v===null),"original177 native fieldsNULL");
 req(eq(H.reviews,S.source_control.source_review_references)&&eq(H.reviews,MD.source_review_references)&&MD.source_review_reruns===0,"all closed source reviews reused without rerun");
 req(eq(S.targets,MD.targets)&&MD.counts.fresh_modules===6&&MD.counts.full_endpoints===12&&MD.counts.explicit_arguments===177&&MD.counts.native_stages===18,"whole composite target selection");
 req(MD.current_execution===null&&MD.current_carrier===null&&MD.mathematical_source_changes===0&&MD.audit_changes===0,"no current observation or mathematical mutation");
 const old=JSON.parse(get(I.originals.original_five_scope));
 req(old.targets.length===5&&old.counts.native_stages===15&&eq(old.targets.map(r=>pin(r.source)),S.targets.slice(0,5).map(r=>pin(r.source)))&&eq(old.targets.map(r=>pin(r.audit)),S.targets.slice(0,5).map(r=>pin(r.audit))),"five-module177 preparatory source/audit scope retained separately");
 req(WI.schema==="p196-root179-x-prefix-consumer-publication-index-v1"&&WI.native_invocations===0&&WI.native_admission===null&&WI.independent_proof_review===null,"witness original author/native status honest");
 req(eq(pin(WI.selected.source),pin(S.targets[5].source))&&eq(pin(WI.selected.audit),pin(S.targets[5].audit))&&eq(pin(WI.selected.endpoints),pin(S.targets[5].source_metadata)),"witness exact source/audit/API");
 req(W.scope.public_endpoints===2&&W.scope.explicit_arguments===0&&Object.values(W.future_native_bindings).every(v=>v===null),"witness full0+0 and unobserved future native");
 req(Object.values(W.not_claimed).every(v=>v===true)&&W.mathematical_claims.incoming_final_carry===0&&W.mathematical_claims.outgoing_X_final_carry===1,"witness nongrowing predecessor/growing X; no actual196/global claim");
 function parse(header,prefix){
  let i=prefix.length,args=[];while(i<header.length){while(/\s/.test(header[i]||""))i++;if(header[i]===":")return {args,result:header.slice(i+1).trim()};
   if(header[i]!=="(")throw Error("Unexpected complete binder");const start=++i;let d=1;for(;i<header.length&&d;i++){if(header[i]==="(")d++;else if(header[i]===")")d--;}
   if(d)throw Error("Unclosed binder");const q=header.slice(start,i-1);let c=-1,depth=0;for(let j=0;j<q.length;j++){if("([{".includes(q[j]))depth++;if(")]}".includes(q[j]))depth--;if(q[j]===":"&&depth===0){c=j;break;}}
   if(c<0)throw Error("Untyped binder");for(const name of q.slice(0,c).trim().split(/\s+/))args.push({name,type:q.slice(c+1).trim()});
  }throw Error("Missing result type");
 }
 const norm=s=>s.replace(/\s+/g,"");let count=0,args=0,queries=0,audits=0;
 for(let i=0;i<S.targets.length;i++){
  const r=S.targets[i],m=original[i],src=get(r.source),audit=get(r.audit),meta=get(r.source_metadata);
  req(src===m.source.raw&&audit===m.audit.raw&&meta===m.metadata.raw,r.module+" whole exact originals");
  req(eq(pin(r.source),pin(m.source))&&eq(pin(r.audit),pin(m.audit))&&eq(pin(r.source_metadata),pin(m.metadata)),r.module+" original byte records");
  req(eq(src.match(/^import \S+$/gm),["import P196.Foundations.LychrelDigitSums"])&&eq(r.imports,["P196.Foundations.LychrelDigitSums"]),r.module+" sole Foundation import");
  req(eq(audit.match(/^import \S+$/gm),["import "+r.module]),r.module+" exact full imported audit");
  req(eq(src.match(/^namespace \S+$/gm),["namespace "+r.module])&&eq(src.match(/^end \S+$/gm),["end "+r.module]),r.module+" source namespace");
  req(!/\b(?:sorry|admit)\b/.test(src)&&!/^\s*(?:axiom|unsafe)\b/m.test(src)&&!/\b(?:sorry|admit)\b/.test(audit)&&!/^\s*(?:axiom|unsafe)\b/m.test(audit),r.module+" no-hole/unsafe boundary");
  const sq=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),aq=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  req(eq(sq,r.source_query_tokens)&&eq(sq.map(x=>x.includes(".")?x:r.module+"."+x),r.source_axiom_endpoints),r.module+" exact source query token resolution");
  req(eq(aq,r.endpoints)&&eq(aq,r.audit_axiom_endpoints),r.module+" complete audit axiom queries");
  req(eq([...src.matchAll(/^theorem ([^\s]+)/gm)].map(x=>r.module+"."+x[1]),r.endpoints),r.module+" all public theorem endpoints");
  req([...audit.matchAll(/^example(?:\s|$)/gm)].length===r.audit_examples&&r.full_statements.length===m.interfaces.length,r.module+" complete imported example cardinality");
  req(r.classification==="NEW_SOURCE"&&r.prior_native_attempts===0&&r.source_native_acceptance===null&&r.supplemental_statements.length===0&&r.supplemental_explicit_arguments===0,r.module+" no inherited admission or supplemental widening");
  let moduleArgs=0;
  for(let j=0;j<r.full_statements.length;j++){
   const s=r.full_statements[j],e=m.interfaces[j],short=s.endpoint.split(".").pop(),p=parse(s.public_header,"theorem "+short),a=parse(s.full_header,"example");
   req(s.public_header===e.header.trimEnd()&&src.split(s.public_header+" := by").length===2,s.endpoint+" exact public theorem header");
   req(audit.split(s.full_block).length===2&&audit.split(s.full_header+s.header_delimiter).length===2,s.endpoint+" exact full imported type/block");
   req(eq(p.args,s.arguments)&&eq(p.args.map(x=>x.name),e.arguments)&&eq(s.argument_names,e.arguments)&&s.explicit_arguments===e.arity,s.endpoint+" all public argument names/types/count");
   req(eq(p.args.map(x=>[x.name,norm(x.type)]),a.args.map(x=>[x.name,norm(x.type)]))&&norm(p.result)===norm(e.return_type)&&norm(a.result)===norm(e.return_type),s.endpoint+" full audit premises/result unchanged");
   const tokens=s.full_call.split(/\s+/),token=tokens[0].replace(/^@/,""),resolved=token.includes(".")?token:r.module+"."+token;
   req(resolved===s.endpoint&&s.full_call_resolved_endpoint===s.endpoint&&token===s.full_call_token&&eq(tokens.slice(1),s.argument_names),s.endpoint+" exact complete argument application");
   req(audit.split("  exact "+s.full_call+"\n").length===2&&(token.includes(".")||audit.split("\n").filter(l=>l==="open "+r.module).length===1),s.endpoint+" exact application line and short-name namespace");
   req(s.audit_git_blob===r.audit.git_blob,s.endpoint+" caller audit identity");
   count++;args+=s.explicit_arguments;moduleArgs+=s.explicit_arguments;
  }
  req(moduleArgs===r.primary_explicit_arguments&&moduleArgs===r.audit_explicit_arguments&&eq(r.audit_example_arities,arities[i]),r.module+" full per-module arity sums");
  queries+=sq.length;audits+=aq.length;
 }
 req(count===12&&args===177&&queries===11&&audits===12,"twelve full endpoints/177 arguments/eleven source and twelve audit queries");
 const ng=S.targets[2];req(ng.source.git_blob==="13cff7498e699b8379dd68dfc85997aedac47ca5"&&ng.source_axiom_query_status==="NOT_QUERIED"&&ng.source_axiom_endpoints.length===0&&ng.source_print_names.length===0&&ng.audit_example_arities[0]===7,"literal NG7 has no source query and retains full7 audit");
}

function foundation177BoundaryChecks(I,req,eq,pin,get,runtime){
 const C=get(I.selected.controller),S=JSON.parse(get(I.selected.scope)),B=JSON.parse(get(I.selected.inactive)),API=JSON.parse(I.api.body),O=JSON.parse(I.output_contract.body),T=JSON.parse(I.type_closure.body);
 req(eq(API.selected,I.selected)&&eq(O.selected,I.selected)&&eq(pin(T.scope),pin(I.selected.scope)),"selected API/output/type identities");
 req(eq(JSON.parse(C.match(/^SPEC = (.+)$/m)[1]),pin(I.selected.scope))&&eq(JSON.parse(C.match(/^COUNTS = (.+)$/m)[1]),S.counts),"controller SPEC and COUNTS");
 req(S.schema==="p196-foundation177-relaxed-witness-strict-foundation-spec-v1"&&C.includes('spec["schema"] == "'+S.schema+'"')&&S.status==="INACTIVE_SOURCE_ONLY_EXACT_177_AND_RELAXED_WITNESS_PENDING_NATIVE"&&C.includes('spec["status"] == "'+S.status+'"'),"load_spec entry applicability");
 const counts={fresh_modules:6,new_full_endpoints:12,explicit_arguments:177,source_compiles:6,same_object_replays:6,full_audit_files:6,native_stages:18,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:12,initial_context_objects:1,initial_context_files:14,final_context_objects:7,final_context_files:20,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:177,supplemental_explicit_arguments:0,full_audit_examples:12};
 req(eq(S.counts,counts)&&eq(API.counts,counts)&&eq(O.counts,counts)&&eq(T.counts,counts),"exact6/12/177/18 and context counts");
 req(S.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&S.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&Object.keys(S.foundation_context).length===2,"only exact admitted Foundation pair");
 req(eq(S.dependency_closure.initial_context_paths,[...Object.keys(S.foundation_context),...S.targets.flatMap(r=>[r.context_source,r.context_audit])])&&new Set(S.dependency_closure.initial_context_paths).size===14,"strict initial1/14 closure");
 req(eq(S.dependency_closure.final_object_paths,[S.foundation.context_object,...S.targets.map(r=>r.context_object)])&&S.dependency_closure.final_object_paths.length===7,"strict final7/20 closure");
 req(eq(S.dependency_closure.edges,S.targets.map(r=>({from:r.module,to:S.foundation.module})))&&S.dependency_closure.old_native_stages===0&&S.dependency_closure.other_parent_objects_installed===0,"only Foundation dependencies");
 req(API.binding.keys.length===23&&API.copy_contract.required_fields.length===30&&API.direct_input_files.length===3,"binding23/copy30/direct3");
 req(eq(API.binding.keys,Object.keys(B))&&eq(API.binding.current_null_fields,Object.keys(B).filter(k=>B[k]===null))&&API.binding.current_null_fields.length===14,"fourteen current binding fieldsNULL");
 req(B.schema===API.binding.schema&&C.includes('binding["schema"] == "'+B.schema+'"')&&B.supplier_mode===API.binding.supplier_mode&&C.includes('binding["supplier_mode"] == "'+B.supplier_mode+'"'),"binding schema/mode joins");
 req(B.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&B.state!==API.binding.active_state&&C.includes('binding["state"] == "'+API.binding.active_state+'"'),"inactive fails active predicate");
 req(eq(pin(B.controller_record),pin(I.selected.controller))&&eq(pin(B.scope_record),pin(I.selected.scope)),"inactive exact selected pins");
 req(C.indexOf("check_binding(binding, spec)",C.indexOf("def __init__"))<C.indexOf("super().__init__"),"binding gate before native initialization");
 req(B.current_native_prior_attempts===0&&B.provider_requests_by_component===0&&B.accepted_dependency_native_runs===0,"no prior/provider/accepted rerun");
 req(eq(S.foundation_copy_contract,API.copy_contract)&&C.includes('copy["schema"] == "'+S.foundation_copy_contract.schema+'"')&&C.includes('set(copy) == set(s["foundation_copy_contract"]["required_fields"])'),"exact30-field copy contract");
 for(const k of ["current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated"])req(C.includes('copy["'+k+'"] is True'),"current authentication "+k);
 for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","historical_archive_extractions","current_native_prior_attempts"])req(C.includes('copy["'+k+'"] == 0'),"copy excludes "+k);
 req(C.includes('copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2')&&C.includes('copy["native_acceptance_claimed"] is False'),"copy only one pair/no credit");
 req(C.includes('require(exact_paths(self.inputs) == expected_inputs')&&C.includes('g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current carrier")')&&C.includes('pin(copy["current_carrier_record"]) == pin(b["current_carrier_record"])'),"direct input and physical whole carrier joins");
 req(eq(S.exact_runtime_zip_record,{bytes:563141676,sha256:"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",git_blob:"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"})&&C.includes('pin(copy["current_runtime_archive_record"]) == pin(s["exact_runtime_zip_record"])'),"exact direct R95 archive");
 req(S.runtime.regular_file_count===4672&&S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&S.source_control.historical_compact_reference_only===true,"full R95 manifest/historical compact qualification");
 const donor=JSON.parse(get(I.inverse.pairs.find(p=>p.path==="scope.json").before));
 req(eq(S.limits,donor.limits)&&eq(S.runtime,donor.runtime)&&eq(S.allowed_axioms,donor.allowed_axioms),"inherited limits/runtime/axioms unchanged");
 req(eq({...S.exporter_limits,raw_export_max_files:49},donor.exporter_limits),"only exact raw-file cap changes");
 req(eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}),"one1200 group/prior0");
 req(S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.default_stack_unchanged===true,"original1800/8GiB/oneCPU/default stack");
 req(C.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&C.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))'),"cumulative group cap subtracts used allowances");
 for(const k of ["current_carrier","current_runtime_materialization","current_foundation_copy","current_execution","current_output","current_native_acceptance"])req(API[k]===null,"unobserved current slot "+k);
 req(S.future_current_execution===null&&S.future_carrier_authority===null&&S.future_foundation_copy===null,"scope future current authorityNULL");
 const expected=new Map([["foundation177_relaxed_witness.py",I.selected.controller],["scope.json",I.selected.scope],["run-binding.inactive.json",I.selected.inactive],...S.helpers.map(r=>[r.path,r.record]),...S.authority_files.map(r=>[r.path,r.record]),...S.fixed_input_files.map(r=>[r.path,r])]);
 req(expected.size===29&&eq([...expected.keys()].sort(),Object.keys(runtime).sort())&&S.authority_files.length===12&&S.fixed_input_files.length===12,"complete29-file source closure");
 for(const[path,r]of expected)req(eq(pin(runtime[path]),pin(r)),"runtime/source pin "+path);
 return {C,S,API};
}

function foundation177NativeOutputChecks(req,eq,get,C,S,API){
 const engine=get(S.helpers[0].record),exporter=get(S.helpers[1].record);
 req(S.helpers[0].record.git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&S.helpers[1].record.git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","unchanged process/export helpers");
 const clauses=[
 ['source_observed = observations["compile"] if row["source_axiom_endpoints"] else None',"absent query yields null semantic observation"],
 ['"source_print_observations": observations["compile"]',"original compile-print map retained"],
 ['"observed_axioms_origin": "FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"',"full audit-after-replay origin"],
 ['set(observations["audit"]) == set(row["endpoints"])',"complete audit set"],
 ['for endpoint in row["source_axiom_endpoints"]',"only queried source maps compared"],
 ['source_text == original["source"]["raw"]',"whole source bytes"],
 ['audit_text == original["audit"]["raw"]',"whole audit bytes"],
 ['statement["public_header"] + " := by"',"full public header"],
 ['statement["full_header"] + statement["header_delimiter"]',"full audit header"],
 ['audit_text.count("  exact " + statement["full_call"] + "\\n") == 1',"zero-argument exact application line"],
 ['statement["full_call_resolved_endpoint"] == statement["endpoint"]',"resolved full caller"],
 ['not re.search(r"\\b(?:sorry|admit)\\b", source_text)',"source no-hole runtime check"],
 ['not re.search(r"\\b(?:sorry|admit)\\b", audit_text)',"audit no-hole runtime check"],
 ['len(initial) == 14 and len(self.objects) == 1',"strict initial1/14"],
 ['len(self.accepted) == 6 and len(self.objects) == 7 and len(final) == 20',"strict final7/20"],
 ['len(self.stage_records) == 18',"all18 stages"],
 ['all(r["status"] == "PASS" for r in self.stage_records)',"all stage statusPASS"],
 ['all(self.objects[m] == old for m, old in self.parent_objects.items())',"accepted object unchanged"],
 ['all(final[p] == old for p, old in self.parent_snapshot.items())',"accepted source epoch unchanged"],
 ['"partial_object_presence_is_not_acceptance": True',"failed object presence not accepted"],
 ['"completed_prefix_requires_separate_root_and_peer_admission": failure is not None',"failure prefix requires independent admission"],
 ['"status": self.status if failure is None else "FAILED_NO_FULL_177_RELAXED_WITNESS_ACCEPTANCE"',"whole-batch failure status"]
 ];
 for(const[text,label]of clauses)req(C.includes(text),label);
 req(!C.includes('require(observations["compile"] == observations["audit"]'),"NG7 absence not equated to full audit observations");
 req(engine.includes('expected_prints = row["source_axiom_endpoints"]')&&engine.includes('expected_prints = [s["endpoint"] for s in row["full_statements"]]')&&engine.includes('require(set(values) == set(expected)')&&engine.includes('require(all(set(x) <= set(allowed) for x in values.values())'),"inherited exact query subsets/full audits/standard axioms");
 req(eq(S.allowed_axioms,["Classical.choice","Quot.sound","propext"])&&engine.includes('command = [str(self.checker), "-v", module]')&&engine.includes('require(after == before, "Official replay changed its object or imports")'),"official same-object replay and ordinary axioms");
 const run=C.slice(C.indexOf("    def run(self):"),C.indexOf("    def close_receipt(self, failure):"));
 req(run.indexOf('self.observed_compiler("before-native")')<run.indexOf('for row in self.scope["targets"]')&&run.indexOf('self.observed_compiler("after-native")')>run.indexOf('self.accepted[row["module"]]'),"both compiler observations bracket native group");
 req(run.includes('for kind in ("compile", "replay", "audit"):')&&run.includes('observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")')&&run.indexOf('self.accepted[row["module"]]')>run.indexOf('for kind in ("compile", "replay", "audit")'),"serial full triples before acceptance");
 const stages=S.targets.flatMap((_,i)=>["compile","replay","audit"].map((k,j)=>String(3*i+j+1).padStart(2,"0")+"-"+k)),raw=[];
 for(const phase of ["before-native","after-native"]){for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/compiler-"+phase+"/"+n);raw.push("compiler-"+phase+".json");}
 for(const phase of stages){for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+phase+"/"+n);for(const d of ["stage-inputs","stage-results"])raw.push(d+"/"+phase+".json");}
 raw.push("foundation177-relaxed-foundation-validation.json","foundation177-relaxed-acceptance.json","attempt-result.json");
 req(eq(S.output_contract.native_stage_prefixes,stages)&&stages.length===18&&eq(API.output.native_raw_members,raw)&&raw.length===121&&new Set(raw).size===121,"literal18 stages and complete121 original bijection");
 req(eq(API.output.derivation,{native_stage_files:108,compiler_files:10,extra_receipts:3})&&S.exporter_limits.raw_export_max_files===121&&S.exporter_limits.raw_export_chunk_bytes===32768&&C.includes('len(self.raw_exporter.completed) == 121'),"bounded121 derived from108+10+3");
 for(const n of S.output_contract.extra_native_members)req(C.includes('self.export("required", "'+n+'")'),"required extra original "+n);
 req(C.includes('self.export("stage", name)')&&C.includes('self.export("process", "compiler-" + phase)')&&C.includes('self.export("emit", "compiler-" + phase + ".json")'),"all stage/compiler bundles exported");
 req(exporter.includes('"retained302-validation.json"')&&exporter.includes('"continuation-acceptance.json"')&&!C.includes('g.write_json(self.evidence / "retained302-validation.json"')&&!C.includes('g.write_json(self.evidence / "continuation-acceptance.json"'),"legacy optional exporter names remain absent");
 req(eq(S.output_contract.separate_host_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"])&&S.output_contract.separate_host_originals_added_to_native===false&&API.output.separate_host_prefix===null&&API.output.separate_host_transfer_ids===null,"separate2 outside121; future framing unbound");
 req(C.includes('"FOUNDATION177_RELAXED_WITNESS_ATTEMPT "')&&C.includes('"FOUNDATION177_RELAXED_WITNESS_FAILURE "')&&API.output.acceptance_status==="FOUNDATION177_AND_RELAXED_WITNESS_TWELVE_ENDPOINTS_ACCEPTED"&&C.includes('self.status = "'+API.output.acceptance_status+'"'),"literal markers and complete success status");
 req(C.includes('self.protected_unchanged(full=True)')&&engine.includes("self.carrier_path"),"protected source/runtime/whole-carrier custody");
}

function verifyFoundation177RelaxedWitnessSource(I,U){
 const checks=[],req=(ok,name)=>checks.push({name,pass:!!ok});
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 req(I.schema==="p196-foundation177-relaxed-witness-complete-source-review-input-v1"&&I.status==="COMPLETE_SOURCE_ONLY_NO_EXECUTION_FIXTURES","complete source-only input schema");
 req(Object.values(I.operations).every(v=>v===0),"no actual/native/decoder/fixture/old-gate/original operation");
 for(const [name,w]of [["utility",I.utility],["API",I.api],["output contract",I.output_contract],["type closure",I.type_closure]])req(eq(pin(identity(w.body)),pin(w.record)),name+" complete byte identity");
 req(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","literal byte utility");
 const pool=I.inverse.body_pool;
 for(const [git,w]of Object.entries(pool))req(w.record.computed_git_blob===git&&eq(pin(identity(w.body)),pin(w.record)),"whole source pool "+git);
 const get=r=>{const w=pool[r.git_blob||r.computed_git_blob];if(!w)throw Error("Missing complete source body");req(eq(pin(w.record),pin(r)),"source reference "+(r.git_blob||r.computed_git_blob));return w.body;};
 const runtime=foundation177InverseChecks(I,U,req,eq,pin,get);
 const {C,S,API}=foundation177BoundaryChecks(I,req,eq,pin,get,runtime);
 foundation177InterfaceChecks(I,U,req,eq,pin,get,S);
 foundation177NativeOutputChecks(req,eq,get,C,S,API);
 req(I.syntax_qualification.status==="UNAVAILABLE_NOT_EXECUTED"&&I.syntax_qualification.python_processes_started===0,"unavailable Python AST capability disclosed");
 req(I.authorship.component_and_witness_source_author==="CurrentGaps","component and witness authorship disclosed");
 const failures=checks.filter(r=>!r.pass);
 return {schema:"p196-foundation177-relaxed-witness-author-source-checks-v1",status:failures.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_NATIVE_UNRUN",selected:I.selected,scope:{modules:6,full_endpoints:12,explicit_arguments:177,native_stages:18,raw_originals:121,source_queries:11,full_audit_queries:12,strict_context:[1,2,1,14,7,20]},inverse_counts:I.inverse.counts,checks,failures,passed:checks.length-failures.length,failed:failures.length,operations:I.operations,syntax_qualification:I.syntax_qualification,claim_limit:"Source/data/full inverse verification only; mathematical sources and prior reviews remain literal, and no native result or admission is supplied.",check_count:checks.length};
}
