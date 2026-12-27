function verifyStdOnlyLocal13IndependentSource(input,U){
 "use strict";
 const checks=[],memo=new Map();
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const check=(name,pass,evidence)=>checks.push({name,pass:pass===true,evidence:evidence===undefined?null:evidence});
 const eq=(name,a,b)=>check(name,canon(a)===canon(b));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 function id(body){if(!memo.has(body))memo.set(body,U.rawIdentity(U.utf8Encode(body,33554432)));return memo.get(body);}
 function read(name,w){eq(name+" full identity",id(w.body),pin(w.record));return w.body;}
 function parsed(name,w){return JSON.parse(read(name,w));}
 function has(name,body,tokens){tokens.forEach((t,i)=>check(name+" "+i,body.includes(t),t));}
 function ordered(name,body,tokens){let off=-1,okay=true;for(const t of tokens){off=body.indexOf(t,off+1);if(off<0){okay=false;break;}}check(name,okay,tokens);}
 function method(body,name){
  const rows=body.split("\n"),p=new RegExp("^( *)def "+name+"\\("),first=rows.findIndex(l=>p.test(l));
  if(first<0)throw Error("Missing reviewed method "+name);const indent=rows[first].match(p)[1].length;
  let end=rows.length;for(let n=first+1;n<rows.length;n++){const m=rows[n].match(/^( *)(?:def|class) /);if(m&&m[1].length<=indent){end=n;break;}}
  return rows.slice(first,end).join("\n").trimEnd();
 }
 const I=parsed("complete original source input",input.author_input),A=parsed("sole author index",input.author_index);
 read("literal utility",input.utility);
 eq("utility exact",input.utility.record.computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const H=parsed("prior source handoff",I.handoff),P=parsed("literal source payload",I.payload),R=parsed("existing source peer",I.source_peer),RT=parsed("reused runtime-scope authority",I.runtime_scope);
 const V=parsed("complete native source inverse",I.inverse),files={};
 for(const f of I.files){check("unique source path "+f.path,!(f.path in files));files[f.path]=f;eq("whole supplied body "+f.path,id(f.body),pin(f.record));}
 eq("complete file count",I.files.length,12);eq("native runtime path count",I.runtime_paths.length,9);
 eq("selected controller pin",files["std_only_local13.py"].record.computed_git_blob,input.expected.controller);
 eq("selected scope pin",files["scope.json"].record.computed_git_blob,input.expected.scope);
 eq("selected inactive pin",files["run-binding.inactive.json"].record.computed_git_blob,input.expected.inactive);
 eq("selected complete inverse",I.inverse.record.computed_git_blob,input.expected.inverse);
 eq("index controller",pin(A.selected_controller),id(files["std_only_local13.py"].body));
 eq("index scope",pin(A.selected_scope),id(files["scope.json"].body));
 eq("index inactive",pin(A.inactive_binding),id(files["run-binding.inactive.json"].body));
 eq("index native file closure",A.runtime_files,I.runtime_paths.map(path=>({path:A.directory+"/"+path,record:pin(files[path].record)})));
 let stages=0,positions=0,donors=0;
 eq("inverse pairs",V.pairs.length,12);
 for(const [n,p]of V.pairs.entries()){
  check("inverse path "+n,p.path===A.directory+"/"+p.key&&p.key in files);
  eq("new path absence "+n,p.before.present,false);eq("new path before bytes "+n,p.before.body,"");
  eq("new path installed "+n,p.after.present,true);
  eq("inverse before byte record "+n,id(p.before.body),pin(p.before.record));
  eq("inverse after byte record "+n,id(p.after.body),pin(p.after.record));
  eq("inverse selected endpoint "+n,p.after.body,files[p.key].body);
  let b=p.before.body;
  for(const [j,s]of p.stages.entries()){
   stages++;eq("stage before identity "+n+"/"+j,id(b),pin(s.before_record));
   let previous=Infinity;
   for(const [k,e]of s.positions.entries()){
    positions++;check("descending exact position "+n+"/"+j+"/"+k,Number.isSafeInteger(e.offset)&&e.offset>=0&&e.offset<=previous);previous=e.offset;
    eq("position deletion "+n+"/"+j+"/"+k,b.slice(e.offset,e.offset+e.remove.length),e.remove);
    b=b.slice(0,e.offset)+e.insert+b.slice(e.offset+e.remove.length);
   }
   eq("stage after identity "+n+"/"+j,id(b),pin(s.after_record));
  }
  eq("inverse complete forward "+n,b,p.after.body);
  for(let j=p.stages.length-1;j>=0;j--)for(let k=p.stages[j].positions.length-1;k>=0;k--){
   const e=p.stages[j].positions[k];eq("reverse inserted span "+n+"/"+j+"/"+k,b.slice(e.offset,e.offset+e.insert.length),e.insert);
   b=b.slice(0,e.offset)+e.remove+b.slice(e.offset+e.insert.length);
  }
  eq("inverse complete reverse "+n,b,p.before.body);
  if(p.donor){donors++;eq("literal donor whole identity "+n,id(p.donor.body),pin(p.donor.record));eq("literal donor retained "+n,p.after.body,p.donor.body);eq("literal donor edit count "+n,p.donor.modifications,0);}
 }
 eq("inverse stage total",stages,13);eq("inverse position total",positions,15);eq("six literal donors",donors,6);
 eq("declared inverse counts",[V.pair_count,V.stage_count,V.position_count],[12,13,15]);
 const C=files["std_only_local13.py"].body,S=JSON.parse(files["scope.json"].body),B=JSON.parse(files["run-binding.inactive.json"].body);
 const IC=JSON.parse(files["InputContract.json"].body),OC=JSON.parse(files["OutputContract.json"].body),AT=JSON.parse(files["RuntimeAuthorityTemplate.json"].body);
 const G=files["helpers/standalone_gate.py"].body,X=files["helpers/export_stage_bytes.py"].body;
 eq("literal engine",id(G).computed_git_blob,input.expected.helpers[0]);eq("literal exporter",id(X).computed_git_blob,input.expected.helpers[1]);
 eq("closed native counts",S.counts,{new_targets:2,new_endpoints:9,new_arguments:6,native_stages:6,compiler_observations:2,restored_project_objects:0,initial_objects:0,initial_context_files:4,final_objects:2,final_context_files:6,Foundation_restoration:0,old31_restoration:0,accepted_dependency_native_runs:0});
 eq("no infrastructure",S.infrastructure,[]);eq("no accepted project suppliers",S.accepted_dependencies,[]);eq("empty parent context",S.parent_context,[]);
 eq("strict R95 runtime reused literally",S.runtime,RT.runtime);eq("strict inherited limits",S.limits,RT.limits);
 eq("cumulative native cap",S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});
 eq("prior native debit",[S.native_prior_debits.wall_seconds,S.native_prior_debits.cpu_seconds],[0,0]);
 eq("resource tuple",[S.limits.virtual_memory_bytes,S.limits.threads,S.limits.per_audit_wall_seconds,S.limits.cleanup_wall_seconds],[8589934592,1,60,3]);
 eq("same exact three allowed axioms",S.allowed_axioms,["Classical.choice","Quot.sound","propext"]);
 eq("runtime inventory",S.runtime.regular_file_count,4672);
 eq("runtime manifest",S.runtime.manifest_sha256,"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 eq("exact source imports",S.targets.map(t=>t.imports),[["Std"],[S.targets[0].module]]);
 eq("exact source bytes",S.targets.map(t=>t.source.git_blob),input.expected.sources);
 eq("exact full audits",S.targets.map(t=>t.audit.git_blob),input.expected.audits);
 eq("exact target statement counts",S.targets.map(t=>t.full_statements.length),[5,4]);
 eq("full9 arities",S.targets.flatMap(t=>t.full_statements.map(q=>q.explicit_arguments)),[0,1,0,0,1,4,0,0,0]);
 let endpointCount=0,argumentCount=0;
 for(const [n,t]of S.targets.entries()){
  const source=files[t.source.path].body,audit=files[t.audit.path].body;
  eq("source pinned "+n,id(source),pin(t.source));eq("audit pinned "+n,id(audit),pin(t.audit));
  eq("source import edge "+n,[...source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),t.imports);
  eq("audit import edge "+n,[...audit.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),[t.module]);
  check("audit qualified target namespace "+n,audit.includes("open "+t.module+"\n"));
  check("source exact namespace "+n,source.includes("namespace "+t.module+"\n")&&source.includes("end "+t.module+"\n"));
  eq("source print observations "+n,[...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1].startsWith("P196.")?m[1]:t.module+"."+m[1]),t.source_axiom_endpoints);
  eq("audit print observations "+n,[...audit.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1].startsWith("P196.")?m[1]:t.module+"."+m[1]),t.endpoints);
  eq("full audit example cardinality "+n,[...audit.matchAll(/^example(?: |:)/gm)].length,t.full_statements.length);
  eq("exact selected context source "+n,t.context_source,t.module.replaceAll(".","/")+".lean");
  eq("exact selected context object "+n,t.context_object,t.module.replaceAll(".","/")+".olean");
  for(const q of t.full_statements){
   endpointCount++;argumentCount+=q.explicit_arguments;
   check("full source header "+q.endpoint,source.includes(q.public_header+q.header_delimiter));
   check("full imported caller "+q.endpoint,audit.includes(q.full_example));
   eq("full binder names "+q.endpoint,q.argument_names.length,q.explicit_arguments);
   eq("full audit authority "+q.endpoint,q.audit_git_blob,t.audit.git_blob);
   check("full endpoint observation "+q.endpoint,t.endpoints.includes(q.endpoint)&&t.source_axiom_endpoints.includes(q.endpoint));
  }
  eq("no source native admission "+n,t.source_native_acceptance,null);
 }
 eq("all nine endpoints",endpointCount,9);eq("all six explicit args",argumentCount,6);
 eq("four immutable input files",S.fixed_input_files.length,4);
 for(const f of S.fixed_input_files){eq("fixed input bytes "+f.path,id(files[f.path].body),pin(f));check("exact source/audit role "+f.path,f.kind==="source"||f.kind==="audit");}
 eq("component runtime path fixed",S.work_directory,"p196-std-only-local13-native");
 eq("input five closed files",IC.total_input_files,5);
 eq("input contract zero-object restore",IC.inherited_project_object_files,0);
 eq("input context transitions",IC.context_transition,{start:{objects:0,files:0},prepared:{objects:0,files:4},after_first:{objects:1,files:5},final:{objects:2,files:6}});
 for(const key of IC.current_unknown_fields)eq("inactive actual field "+key,B[key],null);
 eq("binding has exact zero suppliers",B.restored_project_objects,0);
 eq("binding provider zero",B.provider_requests_by_component,0);
 eq("bound self controller",pin(B.controller_record),id(C));eq("bound self scope",pin(B.scope_record),id(files["scope.json"].body));
 eq("inactive component state",B.state,"INACTIVE_UNBOUND_NO_NATIVE_DISPATCH");
 for(const key of ["future_current_execution","future_current_carrier","future_current_runtime_authority"])eq("scope future NULL "+key,S[key],null);
 for(const key of ["current_execution","root_input_review","runtime_root","runtime_origin","runtime_manifest_record","lean_record","checker_record"])eq("runtime authority future NULL "+key,AT[key],null);
 eq("runtime authority file path",S.input_contract.runtime_only_authority_path,"authority/runtime-validation.json");
 eq("runtime authority current is separate",S.input_contract.current_runtime_binding,null);
 eq("runtime optional carrier unselected",S.input_contract.optional_carrier_selection,null);
 const init=method(C,"__init__"),prepare=method(C,"prepare"),remaining=method(C,"remaining"),run=method(C,"run"),close=method(C,"close_receipt"),bind=method(C,"check_binding"),gst=method(G,"stage"),dep=method(G,"direct_dependencies"),protect=method(G,"protected_unchanged"),snap=method(G,"context_snapshot"),proc=method(G,"process");
 has("exact helper loader",method(C,"import_exact"),['before = path.lstat()','after = path.lstat()','hashlib.sha256(body).hexdigest() != sha','("blob " + str(len(body)) + "\\0").encode("ascii") + body','exec(compile(body, str(path), "exec"), module.__dict__)']);
 has("exact self and external binding",bind,['set(binding) == fields','binding["state"] == ACTIVE_STATE','binding["supplier_mode"] == MODE','os.environ.get("GITHUB_SHA") == binding["source_commit"]','os.environ.get("GITHUB_JOB") == binding["job_name"]','binding["runtime_input_authority"]','"ROOT_AUTHENTICATED_EXACT_R95_RUNTIME_INPUT"','"ROOT_AUTHENTICATED_CURRENT_CARRIER"','"ROOT_AUTHORIZED_EXISTING_LOCAL_RUNTIME"','origin["root_custody_review"]']);
 ordered("constructor literal scope and binding",init,["load_scope()","scope_raw == selected_raw","g.load_json(binding_raw","check_binding(scope, binding)","super().__init__","self.exporter = x.RawStageExporter"]);
 has("owned disjoint inputs",init,["self.inputs.is_relative_to(self.tmp) and self.runtime.is_relative_to(self.tmp)","not self.inputs.is_relative_to(self.runtime) and not self.runtime.is_relative_to(self.inputs)"]);
 has("empty inherited initialized state",method(G,"__init__"),["self.context_fixed = {}","self.objects = {}","self.infra_ready = {}","self.accepted = {}","self.carrier_path = None"]);
 has("zero parent source preparation",prepare,['actual == wanted and len(wanted) == 5','not self.objects and not self.context_fixed and not self.accepted','for row in self.scope["fixed_input_files"]','self.context_fixed[row["context_path"]] = self.install','value["project_objects_supplied"] == 0','value["runtime_inventory_regular_files"] == 4672','g.runtime_inventory(self.scope, self.runtime, True)','value["current_execution"] == execution','value["runtime_origin"] == authority["origin"]']);
 for(const token of ["super().prepare(","validate_current291(","read_nested_compact(",".acquire(","CompactInput(",".objects.update(","self.carrier_path ="]){check("no old restoration entry "+token,!C.includes(token));}
 has("selected code and helpers protected",prepare,["protected_sources = [(Path(__file__).name", '("scope.json", self.binding["scope_record"])','for row in self.scope["helpers"]','g.read_pinned(HERE, relative, record','self.protected_inputs']);
 has("first object accepted before dependent compile",dep,['if module == "Std":','result[module] = self.runtime_records[relative]','require(module in self.objects','fresh is None or module in self.accepted','infra is None or module in self.infra_ready']);
 ordered("serial compile replay audit acceptance",run,["self.prepare()",'self.compiler_observation("before-native")','for row in self.scope["targets"]','self.stage(number, "compile"','self.stage(number, "replay"','self.stage(number, "audit"',"audit_axioms == source_axioms",'self.accepted[row["module"]] =','self.compiler_observation("after-native")',"self.protected_unchanged(full=True)","final_context = self.context_snapshot()","self.remaining()", 'self.status = "STD_ONLY_LOCAL13_TWO_MODULES_NINE_FULL_ENDPOINTS_ACCEPTED"']);
 has("complete success cardinalities",run,["number == 6 and len(self.stage_records) == 6",'all(row["status"] == "PASS" for row in self.stage_records)',"len(self.accepted) == 2 and len(self.objects) == 2","self.infra_ready == {} and len(final_context) == 6"]);
 has("cumulative wall CPU enforcement",remaining,['min(self.limits["overall_wall_seconds"], self.scope["native_group_caps"]["wall_seconds"])','time.monotonic() - self.started','resource.getrusage(resource.RUSAGE_CHILDREN)','self.cpu_start.ru_utime','self.scope["native_group_caps"]["cpu_seconds"]','g.require(wall > 0','g.require(cpu >= 1']);
 has("finite stage/process behavior",proc,["wall, cpu = self.remaining()","timeout = min(wall, stage_limit)","start_new_session=True","kill_group()",'self.limits["cleanup_wall_seconds"]','self.limits["per_stream_bytes"]','"raw_streams_complete": complete','"residual_group_after_leader_exit": residual_group']);
 has("same object full interface",gst,['require(module not in self.objects','observed_axioms(stdout + b"\\n" + stderr','self.scope["allowed_axioms"]','require(after == before, "Imported audit changed objects or source bytes")','require(after == before, "Official replay changed its object or imports")','self.protected_unchanged()']);
 has("strict context equality",snap,["actual == expected","records[name] == old",'records[module.replace(".", "/") + ".olean"] == old','"kernel-replay-ok"']);
 has("full protected runtime",protect,["file_record(path, max(MAX_OBJECT, old[\"bytes\"])) == old","runtime_inventory(self.scope, self.runtime, full, self.runtime_records)","now == self.runtime_records"]);
 has("only approved compiler flags",C,['["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]']);
 has("partial attempt remains diagnostic",close,['"accepted_new_modules": sorted(self.accepted)','"present_output_objects": partial','"partial_objects_are_not_acceptance": True','"FAILED_NO_FULL_LOCAL13_ACCEPTANCE"','self.exporter.collect_existing()']);
 has("raw attempted-stage preservation",method(C,"stage"),["return super().stage(number, kind, row, classification)","finally:",'self.exporter.stage(str(number).zfill(2) + "-" + kind)']);
 has("both raw compiler observations",method(C,"compiler_observation"),["return super().compiler_observation(phase)","finally:",'self.exporter.process("compiler-" + phase)','self.exporter.emit("compiler-" + phase + ".json")']);
 has("runtime original exported",prepare,['g.write_new(self.evidence / "runtime-input-authority.original.json", raw)','self.exporter.required("runtime-input-authority.original.json")']);
 const stageNames=["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"],expectedRaw=[];
 for(const name of ["compiler-before-native",...stageNames,"compiler-after-native"]){
  for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+name+"/"+tail);
  if(name.startsWith("compiler-"))expectedRaw.push(name+".json");else expectedRaw.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
 }
 expectedRaw.push("runtime-input-authority.original.json",S.paths.preparation_receipt,S.paths.acceptance_receipt,S.paths.attempt_receipt);
 eq("exact raw success set50",[...OC.success_native_originals].sort(),expectedRaw.sort());
 eq("raw success count",OC.success_native_file_count,50);eq("raw success unique",new Set(OC.success_native_originals).size,50);
 eq("two compiler processes plus six stages",OC.native_processes_if_success,8);
 eq("stage order",OC.stage_order.map(x=>x.name),stageNames);
 eq("stage module order",OC.stage_order.map(x=>x.module),[...Array(3).fill(S.targets[0].module),...Array(3).fill(S.targets[1].module)]);
 eq("external future host protocol unbound",OC.external_host_binding_protocol,null);
 eq("runtime raw original member",OC.runtime_authority_raw_member,"runtime-input-authority.original.json");
 eq("raw exporter capacity",S.exporter_limits.raw_export_max_files,64);
 check("raw50 within literal exporter cap",50<=S.exporter_limits.raw_export_max_files);
 has("literal exporter reports missing originals",X,["missing_expected_files","raw_bytes_invented","Previously exported raw file changed","full_raw_originals_remain_in_artifact"]);
 eq("native prior scopes no inference",S.result_scope,{local_infinite_run:true,all_thirteen_local_rows:true,finite_symmetric_realization:false,actual196_occurrence:false,p196_return_cycle:false,graph_complete:false});
 eq("existing author source count referenced",A.source_gate.check_count,575);
 eq("existing peer count referenced",R.checks_passed,686);
 eq("no old gates or actual operation",input.operations,{author575_reruns:0,prior_source_peer686_reruns:0,old_native_or_proof_suites:0,actual_or_synthetic_component_invocations:0,python:0,lean:0,provider_archive_log:0,ref_or_activation:0});
 for(const k of ["current_execution","current_runtime_authority","current_carrier","current_native_output"])eq("external NULL "+k,input[k],null);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-std-only-local13-full9-independent-source-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_ZERO_PARENT_STD_FULL9",passed:checks.length-failed.length,failed:failed.length,checks,selected:input.expected,whole_pairs:12,stages:13,positions:15,literal_donors:6,runtime_files:9,native_scope:S.counts,success_raw_originals:50,author575_reexecutions:0,prior_peer686_reexecutions:0,actual_or_synthetic_component_invocations:0,current_execution:null,current_runtime_authority:null,current_carrier:null,qualification:"Source/interface review only; no existing theorem proof or source suite repeated. Runtime authority and future host control remain external."};
}
