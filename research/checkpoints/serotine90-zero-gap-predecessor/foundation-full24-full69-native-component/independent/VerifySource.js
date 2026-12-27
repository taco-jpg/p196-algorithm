"use strict";
function reviewFoundationFull93Source(I,U){
 const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
 const norm=r=>({bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 function pin(a,b,m){U.assertIdentity(norm(a),norm(b),m);}
 function auth(v,m){req(v&&typeof v.body==="string",m+" whole body");pin(id(v.body),v.record,m);return v.body;}
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m),has=(s,t,m)=>req(s.includes(t),m);
 function block(body,name,indent="    "){
  const begin=body.indexOf(indent+"def "+name+"(");req(begin>=0,"Literal function exists "+name);
  const rest=body.slice(begin);const end=rest.slice(1).search(new RegExp("\\n(?:"+indent+"def |class |def )"));
  return end<0?rest:rest.slice(0,end+1);
 }
 function cls(body,name){const start=body.indexOf("class "+name);req(start>=0,"Class exists "+name);const end=body.indexOf("\nclass ",start+1);const main=body.indexOf("\ndef main(",start+1);return body.slice(start,end>=0?end:main>=0?main:body.length);}
 req(I.schema==="p196-foundation-full93-independent-source-input-v1","Independent input schema");
 const idx=JSON.parse(auth(I.author_index,"Sole combined author index")),A=JSON.parse(auth(I.author_input,"Complete author input")),V=JSON.parse(auth(I.inverse,"Complete positioned inverse"));
 pin(id(auth(I.byte_utility,"Byte utility")),A.utility.record,"Literal inherited byte utility");
 req(norm(I.author_index.record).computed_git_blob==="266c892702bd6b111285dd46f6d4eeaa2c4c6984","Selected final author consolidation");
 req(A.selected.length===10&&Object.keys(A.pool).length===20,"Complete ten selected bodies and twenty whole pooled bodies");
 const selected=new Map();
 for(const [key,item]of Object.entries(A.pool)){pin(id(item.body),item.record,"Whole pool body "+key);req(norm(item.record).computed_git_blob===key,"Pool key identity "+key);}
 for(const row of A.selected){req(!selected.has(row.path)&&A.pool[row.body_ref],"Unique complete selected runtime "+row.path);pin(row.record,A.pool[row.body_ref].record,"Selected record");selected.set(row.path,A.pool[row.body_ref]);}
 for(const [name,p]of Object.entries(A.provenance)){pin(p.record,A.pool[p.body_ref].record,"Exact historical source/provenance "+name);}
 const pick=path=>{const v=selected.get(path);req(!!v,"Selected path "+path);return v;};
 const c=pick("foundation_full93.py").body,s=JSON.parse(pick("scope.json").body),b=JSON.parse(pick("run-binding.inactive.json").body);
 const old=A.pool["6201a99b6597b595abca554dad194d36dc4ec464"].body,s69=JSON.parse(A.pool["af0f3f44d5e41c71d76151389396e2055225b84c"].body),s24=JSON.parse(A.pool["5f42cacbbf8c775c33073f4aff92df0c62eb0240"].body);
 const {pool:vp,...structure}=V;same(A.inverse,structure,"Deduplicated input retains the complete inverse structure");
 req(V.pair_count===10&&V.stage_count===21&&V.position_count===43&&V.pairs.length===10,"Exact10/21/43 inverse");
 for(const [key,item]of Object.entries(vp)){pin(id(item.body),item.record,"Inverse whole body "+key);req(A.pool[key]?.body===item.body,"Inverse pool joins full input "+key);}
 let ns=0,np=0,ncopy=0;
 for(const pair of V.pairs){
  const first=A.pool[pair.before.body_ref],last=A.pool[pair.after.body_ref];req(first&&last,"Complete pair endpoint "+pair.role);
  pin(first.record,pair.before.record,"Pair before");pin(last.record,pair.after.record,"Pair after");
  req(pair.after_path.startsWith(A.directory+"/")&&selected.get(pair.after_path.slice(A.directory.length+1))?.body===last.body,"Exact selected publication endpoint "+pair.role);
  let current=first.body;const states=[];
  for(const stage of pair.stages){
   ns++;pin(id(current),stage.before_record,"Positioned complete before");
   req((stage.offset_unit??V.offset_unit)==="JavaScript UTF-16 code units","Exact source offset unit");
   const oldText=current;let end=-1,delta=0;const inverse=[];
   for(const p of stage.positions){
    np++;req(Number.isSafeInteger(p.offset)&&p.offset>=end&&oldText.slice(p.offset,p.offset+p.before.length)===p.before,"Exact nonoverlapping original span "+stage.label+" "+p.offset);
    inverse.push({offset:p.offset+delta,before:p.after,after:p.before});delta+=p.after.length-p.before.length;end=p.offset+p.before.length;
   }
   for(const p of [...stage.positions].reverse())current=current.slice(0,p.offset)+p.after+current.slice(p.offset+p.before.length);
   pin(id(current),stage.after_record,"Positioned complete after");states.push({stage,inverse,oldText});
  }
  req(current===last.body,"Complete forward pair "+pair.role);
  for(const {stage,inverse,oldText}of states.reverse()){
   pin(id(current),stage.after_record,"Reverse complete after");
   for(const p of [...inverse].reverse()){req(current.slice(p.offset,p.offset+p.before.length)===p.before,"Exact reverse span "+stage.label+" "+p.offset);current=current.slice(0,p.offset)+p.after+current.slice(p.offset+p.before.length);}
   pin(id(current),stage.before_record,"Reverse complete before");req(current===oldText,"Whole prior intermediate state");
  }
  req(current===first.body,"Complete reverse pair "+pair.role);
  if(pair.kind==="LITERAL_REVIEWED_BODY_COPY"){ncopy++;req(pair.stages.length===0&&first.body===last.body,"Literal donor source/audit/helper copy");}
 }
 req(ns===21&&np===43&&ncopy===7,"All10 pairs/21 stages/43 positions and seven literal copies");
 same(s.targets,[s24.targets[0],s69.targets[0]],"Both complete target dictionaries remain literal, full24 then full69");
 same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One1200 cumulative group");
 same(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"No unrelated prior debit");
 const allowedChanges=new Set(["schema","status","counts","targets","paths","fixed_input_files","qualification","source_control"]);
 for(const key of Object.keys(s)){if(!allowedChanges.has(key))same(s[key],s69[key],"Unchanged inherited scope section "+key);}
 req(s.targets.length===2&&s.infrastructure.length===0,"Exactly two new targets and no infrastructure");
 same(s.targets.map(x=>x.module),["P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction","P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion"],"Exact selected order");
 same(s.targets.map(x=>x.full_statements.map(y=>y.explicit_arguments)),[[24],[25,44]],"Complete24/25/44 interface counts");
 same(s.counts,{fresh_modules:2,new_full_endpoints:3,explicit_arguments:93,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:4,initial_context_files:64,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:93,supplemental_explicit_arguments:0,full_audit_examples:3},"Exact93 combined counts");
 same(s.counts,idx.counts,"Final index exact combined counts");
 req(s.future_compact_authority===null&&s.future_current_execution===null,"Future runtime remains unbound");
 same(s.parent_context,s69.parent_context,"Exact retained parent25/60 projection");
 req(Object.keys(s.parent_context).length===60&&Object.keys(s.parent_context).filter(x=>x.endsWith(".olean")).length===25,"Parent exact25 objects/60 files");
 req(s.dependency_closure.length===1&&s.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums","Only admitted Foundation supplier");
 const foundation=s.dependency_closure[0];pin(foundation.source,s.parent_context["P196/Foundations/LychrelDigitSums.lean"],"Same-context Foundation source");pin(foundation.object,s.parent_context["P196/Foundations/LychrelDigitSums.olean"],"Same-context Foundation object");
 req(foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&foundation.object.bytes===13922984&&foundation.object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","Exact R95 Foundation bytes, not Runtime36");
 let totalArgs=0;const newPaths=new Set(),interfaces=[];
 for(const row of s.targets){
  const source=pick(row.source.path).body,audit=pick(row.audit.path).body;pin(id(source),row.source,"Literal proof source");pin(id(audit),row.audit,"Literal imported audit");
  const imports=t=>[...t.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  same(imports(source),["P196.Foundations.LychrelDigitSums"],"Literal Foundation-only source import "+row.module);
  same(imports(audit),[row.module],"Imported audit module "+row.module);
  same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.source_print_names,"Complete source queries "+row.module);
  same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.endpoints,"Complete qualified audit queries "+row.module);
  same(row.source_axiom_endpoints,row.endpoints,"Complete normalized source queries "+row.module);
  same(row.audit_axiom_endpoints,row.endpoints,"Complete normalized audit queries "+row.module);
  req(row.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&row.supplemental_statements.length===0,"No empty-query or supplemental substitution "+row.module);
  req([...audit.matchAll(/^example(?:\s|$)/gm)].length===row.full_statements.length,"Every complete imported example retained "+row.module);
  for(const st of row.full_statements){
   req(source.split(st.public_header+" := by").length===2,"Literal full public header "+st.endpoint);
   req(audit.split(st.full_header+st.header_delimiter).length===2&&audit.split(st.full_call).length===2,"Literal full imported header and caller "+st.endpoint);
   req(st.argument_names.length===st.explicit_arguments&&new Set(st.argument_names).size===st.explicit_arguments,"Complete explicit argument names "+st.endpoint);
   req(st.full_call.replace(/\s+/g," ").trim()==="exact "+st.endpoint+" "+st.argument_names.join(" "),"All explicit caller arguments "+st.endpoint);
   totalArgs+=st.explicit_arguments;interfaces.push(st);
  }
  for(const path of [row.context_source,row.context_audit,row.context_object]){req(!newPaths.has(path)&&!Object.prototype.hasOwnProperty.call(s.parent_context,path),"Fresh disjoint context path "+path);newPaths.add(path);}
  req(row.context_source===row.module.replace(/\./g,"/")+".lean"&&row.context_object===row.module.replace(/\./g,"/")+".olean","Exact source/object module path "+row.module);
 }
 req(totalArgs===93&&interfaces.length===3&&newPaths.size===6,"Three full endpoints93 arguments and six eventual files");
 same(s.fixed_input_files,s.targets.flatMap(r=>[{path:r.source.path,record:{bytes:r.source.bytes,sha256:r.source.sha256,git_blob:r.source.git_blob}},{path:r.audit.path,record:{bytes:r.audit.bytes,sha256:r.audit.sha256,git_blob:r.audit.git_blob}}]),"Exactly four source/audit input files");
 for(const [key,sha]of [["full24_independent_index","baadbfac20d5fee4c01146e9d04d55817c8eeb06"],["full69_independent_index","ae61d92adac0868c2947ff7d9c25f72212b9ee19"]]){
  req(A.provenance[key].body_ref===sha,"Reused exact prior component review "+key);
  const p=JSON.parse(A.pool[sha].body);req(typeof p.status==="string"&&p.status.startsWith("PASS"),"Completed prior source verdict retained "+key);
 }
 req(s.source_control.previous_source_and_component_suites_rerun===0&&s.source_control.source_bytes_changed===false&&s.source_control.audit_bytes_changed===false&&s.source_control.actual24_adapter_included===false,"No old proof/component rerun or actual adapter expansion");
 const currentClass=cls(c,"FoundationFull93"),oldClass=cls(old,"OlderThirdSecondFull69");
 req(cls(c,"CompactInput")===cls(old,"CompactInput"),"Complete compact authentication/runtime materialization class literal");
 for(const name of ["__init__","export","validate_parent_receipt","observed_compiler"])req(block(currentClass,name)===block(oldClass,name),"Inherited invoked method literal "+name);
 req(block(currentClass,"remaining").replaceAll("Full93","Full69")===block(oldClass,"remaining"),"One shared cumulative budget implementation literal");
 const remain=block(currentClass,"remaining"),prepare=block(currentClass,"prepare"),run=block(currentClass,"run"),close=block(currentClass,"close_receipt");
 has(remain,'wall, cpu = super().remaining()',"Inherited wall/CPU observation");
 has(remain,'caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)',"Whole-group wall cap");
 has(remain,'caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)',"Whole-group CPU cap");
 req(!run.includes("self.started =")&&!run.includes("cpu_start =")&&!run.includes("FoundationFull93("),"No per-module clock or controller reset");
 has(prepare,"self.objects[relative[:-6].replace(\"/\", \".\")] = installed","Parent object restore without native work");
 has(prepare,'len(self.objects) == 25 and len(self.context_fixed) == 35',"Exact parent25+35 restore");
 has(prepare,'row["module"] not in self.objects and row["module"] not in p["modules"]',"No accepted object replacement");
 has(prepare,'len(self.context_snapshot()) == 64',"All four source/audit inputs installed before first native");
 has(prepare,"object_parent.is_dir() and not object_parent.is_symlink()","Safe existing object output parent");
 has(prepare,'source_text.count(statement["public_header"] + " := by") == 1',"Literal public source retained at execution");
 has(prepare,'audit_text.count(statement["full_call"]) == 1',"Literal complete caller retained at execution");
 has(run,'for row in self.scope["targets"]:',"Target-order native loop");
 has(run,'for kind in ("compile", "replay", "audit"):',"Exact compile/replay/audit order");
 has(run,'number = 0',"One serial stage counter");
 req(run.split('number = 0').length===2&&run.split('number += 1').length===2,"No per-module counter reset");
 has(run,'observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")',"Only new-source stages");
 has(run,'finally:\n                    self.export("stage", name)',"Complete attempted stage export");
 has(run,'observations["compile"] == observations["audit"]',"Compile and full audit axiom maps identical");
 req(run.indexOf('observations["compile"] == observations["audit"]')<run.indexOf('self.accepted[row["module"]] ='),"Module acceptance only after full triple and map equality");
 has(run,'self.observed_compiler("before-native")',"Before-native compiler observation");
 has(run,'self.observed_compiler("after-native")',"After-native compiler observation");
 has(run,'len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 66',"Final27/66 requires both accepted modules");
 has(run,'len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records)',"All six current stage receipts must PASS");
 has(run,'all(self.objects[m] == old for m, old in self.parent_objects.items())',"Every retained parent object unchanged");
 has(run,'all(final[p] == old for p, old in self.parent_snapshot.items())',"Every retained parent context file unchanged");
 req(run.indexOf("self.protected_unchanged(full=True)")<run.lastIndexOf("self.remaining()")&&run.lastIndexOf("self.remaining()")<run.indexOf('self.status = "FOUNDATION_TWO_MODULES_THREE_FULL_ENDPOINTS93_ACCEPTED"'),"Final integrity and budget before whole-batch acceptance");
 has(run,'not self.export_errors and not self.raw_exporter.missing_members',"Complete export prerequisite");
 for(const key of ["canonical_ledger_written","trace_synthesized"])has(run,'"'+key+'": False',"No synthetic historical authority "+key);
 has(close,'"accepted_fresh_modules": self.accepted',"Completed triple evidence survives later failure");
 has(close,'"partial_object_presence_is_not_acceptance": True',"Partial object is diagnostic only");
 has(close,'"FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE"',"Failed combined batch not accepted");
 has(c,'gate = FoundationFull93(spec, spec_raw, binding, binding_raw, prepared)',"One combined component instance");
 has(c,'gate.close_receipt(failure)',"Attempt receipt retained on failure");
 for(const [path,sha]of [["helpers/standalone_gate.py","c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"],["helpers/export_stage_bytes.py","690777b2d99c3ea6284581dbe5f4f1c423d58e91"],["helpers/exact_r95.py","9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"]])req(norm(pick(path).record).computed_git_blob===sha,"Literal reviewed helper "+path);
 const engine=pick("helpers/standalone_gate.py").body,stage=block(engine,"stage");
 has(stage,'require(module not in self.objects',"No accepted compile permitted");
 has(stage,'require(after == before, "Official replay changed its object or imports")',"Replay exact same-object/context epoch");
 has(stage,'require(after == before, "Imported audit changed objects or source bytes")',"Full audit exact epoch");
 has(stage,'expected_prints = [s["endpoint"] for s in row["full_statements"]]',"Full audit observes all complete endpoints");
 has(stage,'self.scope["allowed_axioms"]',"Only allowed axioms");
 req(s.limits.virtual_memory_bytes===8589934592&&s.limits.threads===1&&s.limits.one_cpu===true&&s.limits.per_audit_wall_seconds===60&&s.limits.compiler_version_wall_seconds===30&&s.limits.cleanup_wall_seconds===3,"Strict inherited finite native limits");
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])req(b[key]===null,"Unbound future execution "+key);
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"])req(b.compact_parent[key]===null,"Unbound future carrier "+key);
 pin(b.controller_record,pick("foundation_full93.py").record,"Inactive controller pin");pin(b.scope_record,pick("scope.json").record,"Inactive scope pin");same(b.parent,s.admitted_parent,"Literal admitted parent");
 req(b.state==="INACTIVE_SOURCE_ONLY_FOUNDATION_FULL93_FUTURE_COMPACT25_UNBOUND","Inactive source state");
 has(c,'binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_FOUNDATION_FULL93"',"Inactive state cannot pass execution binding");
 const metadata={};for(const name of ["api","full_types","read_closure","contract","output_contract","author_review"])metadata[name]=JSON.parse(auth(I.metadata[name],"Whole "+name));auth(I.metadata.notes,"Whole author notes");
 const api=metadata.api,t=metadata.full_types,cl=metadata.read_closure,con=metadata.contract,out=metadata.output_contract;
 same(api.counts,s.counts,"API exact combined counts");same(api.dependency_closure,s.dependency_closure,"API Foundation-only closure");
 same(api.ordered_modules.map(r=>r.module),s.targets.map(r=>r.module),"API exact target order");
 same(t.argument_counts,[24,25,44],"FullTypes exact explicit counts");req(t.total_explicit_arguments===93&&t.endpoints.length===3,"FullTypes all three endpoints");
 for(let j=0;j<interfaces.length;j++){const st=interfaces[j],mt=t.endpoints[j];for(const field of ["endpoint","public_header","full_header","header_delimiter","explicit_arguments","argument_names","full_call"])same(mt[field],st[field],"FullTypes literal "+field+" "+st.endpoint);}
 same(cl.native_order,s.targets.map(r=>r.module),"Closure target order");req(cl.nodes.length===3&&cl.edges.length===2&&cl.audit_edges.length===2,"Exact three-node two-import closure");same(cl.runtime_files,A.selected.map(({path,role,record})=>({path,role,record})),"All ten runtime files in closure");
 same(cl.same_runtime,s.runtime,"Exact R95 in closure");
 const ordered=[];let number=0;for(const row of s.targets)for(const kind of ["compile","replay","audit"])ordered.push({name:String(++number).padStart(2,"0")+"-"+kind,module:row.module,kind,full_arguments:row.full_statements.map(x=>x.explicit_arguments)});
 same(out.execution_order,ordered,"Literal six-stage output contract");
 same(out.epochs,[{phase:"restored_accepted_parent",objects:25,files:60},{phase:"all_four_fixed_source_audit_files_installed",objects:25,files:64},{phase:"first_full24_triple",objects:26,files:65},{phase:"second_full69_triple_and_final_compiler",objects:27,files:66}],"Exact four context epochs");
 same(out.budget.native_group_caps,s.native_group_caps,"Output single1200 group");same(out.budget.prior_native_costs,s.prior_native_costs,"Output prior0");
 const raw=[];for(const phase of ["before-native","after-native"]){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/compiler-"+phase+"/"+leaf);raw.push("compiler-"+phase+".json");}
 for(const st of ordered){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+st.name+"/"+leaf);raw.push("stage-inputs/"+st.name+".json","stage-results/"+st.name+".json");}
 raw.push("foundation-full93-parent-validation.json","foundation-full93-acceptance.json","attempt-result.json");
 same(out.original_export.success_files,raw,"Exact complete49 success originals");req(raw.length===49&&new Set(raw).size===49&&out.original_export.success_file_count===49,"49-member success bijection");
 same(out.success.allowed_axioms,s.allowed_axioms,"Allowed axioms retain baseline");
 req(out.success.required_complete_triples===2&&out.success.required_stages===6&&out.success.source_and_audit_axiom_maps_equal===true&&out.success.same_object_kernel_replay_required===true,"Complete both-triple acceptance contract");
 req(out.failure.full_batch_success===false&&out.failure.status==="FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE","Honest incomplete-batch qualification");
 for(const key of ["actual_current_source","actual_current_base","actual_current_run_id","actual_current_job_id","actual_current_attempt","actual_carrier","actual_primary_binding","actual_log","actual_native_outputs","actual_admission"])req(out[key]===null,"Output has no invented current observation "+key);
 const records=new Map();for(const row of A.selected)records.set(A.directory+"/"+row.path,row.record);
 for(const [name,path]of [["author_input","CompleteSourceInput.json"],["inverse","FullInverse.json"],["author_checker","VerifySource.js"],["author_checks","AuthorChecks.json"]]){auth(I[name],"Complete "+name);records.set(A.directory+"/"+path,I[name].record);}
 for(const [name,path]of [["api","API.json"],["full_types","FullTypes.json"],["read_closure","ReadClosure.json"],["contract","Contract.json"],["output_contract","OutputContract.json"],["author_review","AuthorReview.json"],["notes","Notes.md"]])records.set(A.directory+"/"+path,I.metadata[name].record);
 req(records.size===21&&idx.publication_payload_count===21&&idx.publication_file_count===22&&idx.publication.length===21&&idx.publication_paths.length===22,"Complete21 publication payloads plus index");
 const seen=new Set();for(const p of idx.publication){req(records.has(p.path)&&!seen.has(p.path),"Unique complete publication path "+p.path);pin(p,records.get(p.path),"Publication body pin");seen.add(p.path);}
 same([...idx.publication_paths].sort(),[...records.keys(),idx.index_path].sort(),"Exact full22 publication path set");
 pin(idx.author.complete_input,I.author_input.record,"Author complete input record");pin(idx.author.verifier,I.author_checker.record,"Author executable record");pin(idx.author.checks,I.author_checks.record,"Author output record");pin(idx.inverse.record??idx.inverse,I.inverse.record,"Author complete inverse record");
 req(Object.values(I.actions).every(x=>x===0)&&Object.values(A.actions).every(x=>x===0),"No old suite/native/provider/fixture/ref action");
 req(I.current_execution===null&&I.current_outputs===null&&A.future_actual_input===null&&A.future_outer_host===null,"Source-only future authority");
 req(typeof I.disclosure==="string"&&I.disclosure.includes("authorship independence"),"Inherited authorship explicitly disclosed");
 return{schema:"p196-foundation-full93-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_COMBINED_FULL93",check_count:checks.length,checks,selected:idx.selected,inverse:{pairs:10,stages:21,positions:43,literal_copies:7,record:I.inverse.record},counts:s.counts,epochs:out.epochs,success_raw_members:raw,limits:s.limits,group_caps:s.native_group_caps,prior_cost:s.prior_native_costs,author_index:I.author_index.record,old_reviews_reused:[A.provenance.full24_independent_index.record,A.provenance.full69_independent_index.record],actions:I.actions,authorship:I.disclosure,current_execution:null,current_outputs:null};
}
function reviewFoundationFull93Complete(I,U){
 const result=reviewFoundationFull93Source(I,U),A=JSON.parse(I.author_input.body);
 const generated=Function(I.author_checker.body+";return verifyFoundationFull93Source;")()(A,U);
 if(JSON.stringify(generated,null,2)+"\n"!==I.author_checks.body)throw Error("Author405 exact complete output differs");
 result.checks.push("Author405 reproduced exactly once from complete authenticated input");
 result.check_count=result.checks.length;result.author_reproduction={checks:405,invocations:1,exact:true,verifier:I.author_checker.record,input:I.author_input.record,result:I.author_checks.record};return result;
}
