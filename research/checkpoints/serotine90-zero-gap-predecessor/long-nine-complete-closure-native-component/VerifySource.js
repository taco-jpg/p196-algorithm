function verifyLongNineCompleteClosureSource(input, U) {
  "use strict";
  const checks=[];
  function need(condition,name,detail=null) {
    if(!condition)throw new Error("LongNine source gate: "+name+(detail===null?"":" :: "+JSON.stringify(detail)));
    checks.push({name,status:"PASS"});
  }
  function norm(x) { return {bytes:x.bytes,computed_git_blob:x.computed_git_blob??x.git_blob,sha256:x.sha256}; }
  function identity(body) { const r=U.rawIdentity(U.utf8Encode(body,33554432));return norm(r); }
  function stable(x) {
    if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";
    if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
    return JSON.stringify(x);
  }
  const same=(a,b)=>stable(a)===stable(b);
  const exact=(s,part,n=1)=>s.split(part).length-1===n;
  const sorted=a=>[...a].sort();
  function bodyOf(w,label) { need(w&&typeof w.body==="string",label+" whole body");need(same(identity(w.body),norm(w.record)),label+" raw bytes/Git/SHA");return w.body; }
  function jsonOf(w,label) { return JSON.parse(bodyOf(w,label)); }
  need(input.schema==="p196-long-nine-complete-closure-source-input-v1","source-only input schema");
  need(input.status==="SOURCE_ONLY_NO_CURRENT_NATIVE_INPUT_FIXTURE","no current fixture status");
  need(Object.values(input.current).every(x=>x===null),"all current execution/authority/originals NULL");
  need(Object.values(input.operations).every(x=>x===0),"all forbidden operations zero");
  bodyOf(input.utility,"byte utility");
  const inverse=jsonOf(input.inverse,"complete inverse"),pool=inverse.pool;
  need(inverse.schema==="p196-long-nine-complete-closure-full-native-source-inverse-v1","inverse schema");
  need(inverse.counts.pairs===32&&inverse.pairs.length===32,"all32 runtime inverse pairs");
  need(inverse.counts.stages===68&&inverse.counts.positions===86,"68 stages /86 positions");
  need(Object.keys(pool).length===36&&inverse.counts.unique_whole_bodies===36,"36 complete before/after bodies");
  for(const [pin,w]of Object.entries(pool)) {bodyOf(w,"pool "+pin);need(w.record.computed_git_blob===pin,"pool key "+pin);}
  const get=(ref,label)=>{need(ref&&pool[ref.body_ref],label+" body reference");need(same(norm(ref.record),pool[ref.body_ref].record),label+" exact body record");return pool[ref.body_ref].body;};
  const files=new Map();let stages=0,positions=0,literals=0;
  for(const [pi,p]of inverse.pairs.entries()){
    const label="pair"+pi+" "+p.role;
    const before=p.before?get(p.before,label+" before"):"",after=get(p.after,label+" after");
    need(!files.has(p.after_path),label+" unique output path");
    files.set(p.after_path,{record:p.after.record,body:after,pair:p});
    let now=before;
    for(const [si,s]of p.stages.entries()){
      stages++;positions+=s.positions.length;
      need(s.before_record===null?now==="":same(identity(now),norm(s.before_record)),label+" stage"+si+" before identity");
      const ps=[...s.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);
      let end=0;
      for(const [j,v]of ps.entries()){
        need(Number.isInteger(v.offset_utf16)&&v.offset_utf16>=end&&v.offset_utf16+v.before.length<=now.length,label+" stage"+si+" position"+j+" bounds");
        need(now.slice(v.offset_utf16,v.offset_utf16+v.before.length)===v.before,label+" stage"+si+" position"+j+" literal before");
        need(U.utf8Encode(now.slice(0,v.offset_utf16),33554432).length===v.offset_utf8,label+" stage"+si+" position"+j+" UTF8 coordinate");
        end=v.offset_utf16+v.before.length;
      }
      const old=now;
      for(const v of [...ps].reverse())now=now.slice(0,v.offset_utf16)+v.after+now.slice(v.offset_utf16+v.before.length);
      need(same(identity(now),norm(s.after_record)),label+" stage"+si+" after identity");
      let shift=0;const reverse=ps.map(v=>{const q={...v,offset:v.offset_utf16+shift};shift+=v.after.length-v.before.length;return q;});
      let back=now;
      for(const v of reverse.reverse()){
        need(back.slice(v.offset,v.offset+v.after.length)===v.after,label+" stage"+si+" inverse literal");
        back=back.slice(0,v.offset)+v.before+back.slice(v.offset+v.after.length);
      }
      need(back===old,label+" stage"+si+" exact inverse");
    }
    need(now===after,label+" complete forward result");
    if(before===after){literals++;need(p.stages.length===0,label+" literal copy has no invented edit");}
  }
  need(stages===68&&positions===86&&literals===27,"actual complete inverse counters");
  need(input.full_runtime_files.length===32,"32 runtime publication rows");
  for(const row of input.full_runtime_files){
    need(files.has(row.path),"runtime row "+row.role+" exists");
    need(same(norm(row),files.get(row.path).record),"runtime row "+row.role+" identity");
  }
  const byRole=role=>inverse.pairs.find(p=>p.role===role);
  const sourceOf=role=>get(byRole(role).after,role);
  const controller=sourceOf("controller"),scope=JSON.parse(sourceOf("scope")),binding=JSON.parse(sourceOf("inactive_binding"));
  need(same(identity(controller),input.selected.controller),"selected controller");
  need(same(identity(sourceOf("scope")),input.selected.scope),"selected scope");
  need(same(identity(sourceOf("inactive_binding")),input.selected.inactive),"selected inactive");
  const authority=(path)=> {
    const row=scope.authority_files.find(x=>x.path===path);need(!!row,"authority path "+path);
    const f=files.get(inverse.directory+"/"+path);need(!!f,"authority complete body "+path);
    need(same(norm(row.record),f.record),"authority exact pin "+path);return {value:JSON.parse(f.body),body:f.body,record:f.record};
  };
  const handoff=authority("authority/long-nine-handoff.original.json"),amend=authority("authority/long-nine-audit-call-amendment.json");
  const foundation=authority("authority/foundation-copy-authority.json"),root=authority("authority/admitted25-root.original.json"),peer=authority("authority/admitted25-peer.original.json");
  need(handoff.record.computed_git_blob==="700a085129901427f53922e5fda1ae65fe6168e5","literal complete owner handoff");
  need(handoff.value.schema==="p196-long-nine-complete-native-handoff-v1","owner handoff schema");
  need(handoff.value.status==="SOURCE_ONLY_UNCOMPILED","historical source-only status");
  const hs=handoff.value.scope;
  need(hs.target_modules===6&&hs.target_full_endpoints===13&&hs.target_explicit_arguments===87,"handoff6/13/87");
  need(hs.preexisting_context_modules===5&&hs.preexisting_context_endpoints===17&&hs.preexisting_context_arguments===106,"handoff5/17/106");
  need(hs.semantic_module_closure===12&&hs.context_current_objects==="UNBOUND","no authenticated five-context object assumption");
  const originalRows=[...handoff.value.preexisting_context,...handoff.value.modules],originals=new Map(originalRows.map(r=>[r.module,r]));
  need(originals.size===11&&originalRows.length===11,"eleven distinct source rows");
  need(amend.value.schema==="p196-long-nine-one-audit-full-explicit-call-amendment-v1","audit-only amendment schema");
  const ar=amend.value,oldAudit=bodyOf(ar.original_audit,"original unapplied audit"),newAudit=bodyOf(ar.selected_audit,"selected full8 call audit");
  const originalChanged=originals.get(ar.module);
  need(ar.module==="P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture","only FOneAZero audit repaired");
  need(originalChanged.imported_audit.raw===oldAudit,"old92c8 complete literal audit");
  need(ar.original_audit.record.computed_git_blob==="92c8ab1356b6df69f62d01e7393f611baca74b0b","failed source-level audit call history");
  need(ar.selected_audit.record.computed_git_blob==="d912c669eca24436d93a7b903ccf5e9883856a1b","selected eight-argument audit pin");
  const fullCall="@P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture.f_back_one_a_back_zero_future";
  const suffix=" f L hf hL hp h4 hFBack6 hABack7";
  need(exact(oldAudit,fullCall)&&newAudit===oldAudit.replace(fullCall,fullCall+suffix),"only exact32-character argument suffix");
  need(ar.unchanged_public_statement===true&&ar.unchanged_source_body===true&&ar.mathematical_claim_change===false,"no mathematical statement repair");
  need(bodyOf(ar.theorem_source,"literal unchanged FOneAZero source")===originalChanged.source.raw,"complete unchanged proof body");
  need(ar.inverse.pairs===1&&ar.inverse.stages===1&&ar.inverse.positions===1,"audit inverse one pair/span");
  const oldContext=["Scalar","Profiles","Double","DoubleProfiles","Actual"].map(x=>"P196.Direct196Nongrowth."+x);
  const targetNames=handoff.value.modules.map(r=>r.module);
  const ordered=[...oldContext,...targetNames];
  need(same(scope.targets.map(r=>r.module),ordered),"five context then six target order");
  const expectedCounts={fresh_modules:11,new_full_endpoints:30,explicit_arguments:193,source_compiles:11,same_object_replays:11,full_audit_files:11,native_stages:33,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:22,initial_context_objects:1,initial_context_files:24,final_context_objects:12,final_context_files:35,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:193,supplemental_explicit_arguments:0,full_audit_examples:30,fresh_context_modules:5,fresh_context_endpoints:17,fresh_context_arguments:106,fresh_target_modules:6,fresh_target_endpoints:13,fresh_target_arguments:87,semantic_modules_including_foundation:12};
  need(same(scope.counts,expectedCounts),"exact full30/193/33 counts");
  const countLiteral=/^COUNTS = (.+)$/m.exec(controller);need(countLiteral&&same(JSON.parse(countLiteral[1]),expectedCounts),"controller exact literal counts");
  const specLiteral=/^SPEC = (.+)$/m.exec(controller);need(specLiteral&&same(norm(JSON.parse(specLiteral[1])),input.selected.scope),"controller exact scope pin");
  need(same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}),"cumulative1200/zero prior");
  need(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"unchanged recorded overall1800 envelope");
  need(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1&&scope.limits.one_cpu===true&&scope.limits.default_stack_unchanged===true,"8GiB/oneCPU/default stack");
  need(scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.compiler_version_wall_seconds===30,"finite audit/compiler/cleanup bounds");
  need(same(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"]),"unchanged standard axiom allowlist");
  need(scope.infrastructure.length===0,"no infrastructure rebuild");
  need(scope.future_current_execution===null&&scope.future_carrier_authority===null&&scope.future_foundation_copy===null&&scope.future_current_context_authority===null,"all fixed future authorities NULL");
  const hmod="P196.Foundations.LychrelDigitSums";
  need(scope.foundation.module===hmod&&scope.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&scope.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3","one exact historical Foundation pair");
  need(same(scope.foundation_context,{[scope.foundation.context_source]:scope.foundation.source,[scope.foundation.context_object]:scope.foundation.object}),"strict Foundation1/2 copy input");
  need(foundation.value.schema==="p196-root179-critical-ancestry3-foundation-authority-v1","preserved historical Foundation schema");
  need(foundation.record.computed_git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e","preserved historical Foundation authority bytes");
  need(same(foundation.value.runtime,scope.runtime),"literal R95 runtime identity");
  need(scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&scope.runtime.regular_file_count===4672,"exact R95/4672 runtime");
  need(same(scope.foundation_authority.admitted_parent,foundation.value.admitted_parent),"complete accepted parent Foundation provenance");
  need(root.value.schema==="p196-root179-original317-scoped-native-admission-v1"&&peer.value.schema==="p196-original317-independent-native-review-v1","authentic historical authority schemas");
  for(const rel of Object.keys(scope.foundation_context)){
    need(same(norm(root.value.retained_context[rel]),norm(scope.foundation_context[rel])),"Root Foundation identity "+rel);
    need(same(norm(peer.value.final60_context[rel]),norm(scope.foundation_context[rel])),"peer Foundation identity "+rel);
  }
  need(Object.keys(root.value.retained_context).length===60&&Object.keys(peer.value.final25_objects).length===25,"historical complete25/60 retained as authority only");
  need(root.value.canonical_ledger_written===false,"historical ledger boundary preserved");
  const foundationBody=handoff.value.foundation.literal_source;
  need(same(identity(foundationBody.raw),norm(foundationBody.pin))&&same(norm(foundationBody.pin),norm(scope.foundation.source)),"literal Foundation source in handoff");
  const graphNodes=[hmod,...ordered],edges=[];
  const compact=s=>s.replace(/\s+/g,"");
  const qSource=originals.get("P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix").source.raw;
  const frameLabel="def QForwardCascadeFrame (q : Nat → Nat) (L : Nat) : Prop :=\n";
  const frameStart=qSource.indexOf(frameLabel);
  const frame=qSource.slice(frameStart+frameLabel.length,qSource.indexOf("\ntheorem physical_q1127161715_forward_cascade",frameStart)).trim();
  need(frameStart>=0,"literal public cascade-frame definition");
  let examples=0,args=0,contextArgs=0,targetArgs=0;const contextFixed=Object.keys(scope.foundation_context),objectPaths=[scope.foundation.context_object];
  for(const [i,t]of scope.targets.entries()){
    const original=originals.get(t.module),source=files.get(inverse.directory+"/"+t.source.path),audit=files.get(inverse.directory+"/"+t.audit.path);
    need(!!source&&!!audit,t.module+" complete selected source/audit");
    need(same(norm(t.source),source.record)&&same(norm(t.audit),audit.record),t.module+" selected byte identities");
    need(source.body===original.source.raw,t.module+" mathematical source literal");
    need(audit.body===(t.module===ar.module?newAudit:original.imported_audit.raw),t.module+" only authorized audit selection");
    need(same(identity(original.source.raw),norm(original.source.pin))&&same(identity(original.imported_audit.raw),norm(original.imported_audit.pin)),t.module+" original handoff source/audit pins");
    const imports=[...source.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
    need(same(imports,t.imports),t.module+" literal imports");
    need(same([...audit.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[t.module]),t.module+" audit imports its own exact module");
    for(const im of imports){if(im!=="Std"){need(graphNodes.indexOf(im)>=0&&graphNodes.indexOf(im)<graphNodes.indexOf(t.module),t.module+" dependency available before compile "+im);edges.push({from:t.module,to:im});}}
    const sourcePrints=[...source.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    const auditPrints=[...audit.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    need(same(sourcePrints,t.source_print_names),t.module+" exact source print tokens");
    need(same(auditPrints,t.audit_axiom_endpoints)&&same(t.endpoints,t.source_axiom_endpoints)&&same(t.endpoints,auditPrints),t.module+" full source/audit endpoint set");
    need(t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED",t.module+" source queries explicit");
    need(t.supplemental_statements.length===0&&t.supplemental_explicit_arguments===0,t.module+" no supplemental scope");
    need(t.source_native_acceptance===null&&t.prior_native_attempts===0,t.module+" current native acceptance absent");
    const expectedRole=i<5?"PREEXISTING_SOURCE_CURRENT_OBJECT_UNBOUND":"LONG_NINE_TARGET_SOURCE";
    need(t.closure_role===expectedRole&&t.classification==="NEW_SOURCE",t.module+" fresh native classification");
    const exampleBodies=audit.body.split(/^example\b/m).slice(1);
    need(exampleBodies.length===t.audit_examples&&t.full_statements.length===t.audit_examples,t.module+" complete audit example count");
    for(const [j,s]of t.full_statements.entries()){
      const originalEndpoint=original.endpoints[j],full=originalEndpoint.qualified_name??originalEndpoint.name;
      need(s.endpoint===full&&s.explicit_arguments===originalEndpoint.arity&&same(s.argument_names,originalEndpoint.arguments),full+" complete explicit callers");
      need(same(s.arguments.map(a=>a.name),originalEndpoint.arguments),full+" explicit type argument order");
      need(source.body.includes(originalEndpoint.header)&&exact(source.body,s.public_header+s.public_header_delimiter),full+" literal source header/proof separator");
      need(exact(audit.body,s.full_block)&&exact(audit.body,s.full_header+s.header_delimiter)&&exact(audit.body,s.full_call),full+" literal audit header/body/call");
      need(sourcePrints[j]===full||sourcePrints[j]===full.split(".").pop(),full+" actual source namespace resolution");
      let expected=originalEndpoint.header.replace(/^theorem\s+\S+\s*/,"").trim();
      if(expected.includes("QForwardCascadeFrame q L"))expected=expected.replace("QForwardCascadeFrame q L","("+frame+")");
      if(expected.includes("QForwardCascadeFrame (columnSum q L) L"))expected=expected.replace("QForwardCascadeFrame (columnSum q L) L","("+frame.replace(/\bq\b/g,"(columnSum q L)")+")");
      need(compact(expected)===compact(s.full_header.replace(/^example\s*/,"")),full+" exact full statement / frame expansion");
      const callRe=new RegExp("(?:exact\\s+|@)"+full.replace(/\./g,"\\.")+"([^\\n]*)");
      const match=callRe.exec(s.full_block);need(!!match,full+" explicit application exists");
      need(same(match[1].trim().split(/\s+/).filter(Boolean),originalEndpoint.arguments),full+" all explicit arguments supplied");
      need(s.audit_git_blob===t.audit.git_blob,full+" selected audit identity");
      args+=s.explicit_arguments;if(i<5)contextArgs+=s.explicit_arguments;else targetArgs+=s.explicit_arguments;
    }
    need(same(t.audit_example_arities,t.full_statements.map(s=>s.explicit_arguments)),t.module+" audit arity list");
    need(t.primary_explicit_arguments===t.full_statements.reduce((n,s)=>n+s.explicit_arguments,0),t.module+" argument total");
    need(!/\b(?:sorry|admit|native_decide|axiom)\b/.test(source.body),t.module+" no trusted proof escape");
    need(!/\b(?:sorry|admit|native_decide|axiom)\b/.test(audit.body),t.module+" no audit proof escape");
    examples+=t.audit_examples;contextFixed.push(t.context_source,t.context_audit);objectPaths.push(t.context_object);
  }
  need(examples===30&&args===193&&contextArgs===106&&targetArgs===87,"complete explicit30/193 split17/106 plus13/87");
  need(same(scope.dependency_closure.nodes,graphNodes)&&same(scope.dependency_closure.native_topological_order,graphNodes),"twelve-module exact native closure");
  need(same(sorted(scope.dependency_closure.edges.map(stable)),sorted(edges.map(stable)))&&edges.length===17,"exact seventeen direct project-import edges");
  need(same(scope.dependency_closure.initial_context_paths,contextFixed)&&contextFixed.length===24,"initial complete24-file context");
  need(same(scope.dependency_closure.final_object_paths,objectPaths)&&objectPaths.length===12,"final complete12-object paths");
  need(same(scope.dependency_closure.new_context_modules,oldContext)&&same(scope.dependency_closure.new_target_modules,targetNames),"context5/target6 partition");
  need(scope.dependency_closure.unbound_context_objects_restored===0&&scope.dependency_closure.current_context_authority===null,"no preexisting five-object transfer");
  need(scope.fixed_input_files.length===22&&same(scope.fixed_input_files,scope.targets.flatMap(r=>[r.source,r.audit])),"22 exact fresh source/audit inputs");
  need(scope.source_control.mathematical_source_changes===0&&scope.source_control.audit_source_changes===1&&scope.source_control.old_review_or_proof_reexecutions===0,"only one audit change/no old gates");
  need(same(norm(scope.source_control.audit_call_amendment),amend.record)&&same(norm(scope.source_control.handoff_record),handoff.record),"scope exact handoff/repair provenance");
  const donor=get(byRole("controller").before,"donor controller");
  function method(s,name) {
    const marker="    def "+name+"(",start=s.indexOf(marker);
    need(start>=0,"method "+name+" present");
    const next=s.indexOf("\n    def ",start+marker.length);
    return s.slice(start,next<0?s.length:next);
  }
  for(const name of ["export","measured_costs","observed_compiler"])need(method(controller,name)===method(donor,name),"literal inherited wrapper method "+name);
  const engine=files.get(inverse.directory+"/helpers/standalone_gate.py"),exporter=files.get(inverse.directory+"/helpers/export_stage_bytes.py");
  need(engine.record.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","literal native engine");
  need(exporter.record.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","literal raw exporter");
  need(!controller.includes("    def stage(")&&!controller.includes("    def process(")&&!controller.includes("    def compiler_observation("),"native stage/process/compiler methods inherited without overrides");
  need(engine.body.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'),"literal strict compiler flags");
  need(engine.body.includes('require(fresh is None or module in self.accepted, "Fresh dependency not fully accepted")'),"import available only after complete preceding triple");
  need(engine.body.includes('command = [str(self.checker), "-v", module]')&&engine.body.includes('require(after == before, "Official replay changed its object or imports")'),"literal same-object kernel replay");
  need(controller.includes('class LongNineCompleteClosure(g.StandaloneGate):'),"selected class");
  need(controller.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&controller.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))'),"cumulative min1200 wall/CPU guards");
  need(controller.includes('require(wall > 0, "Long-nine complete closure cumulative wall budget exhausted")')&&controller.includes('require(cpu >= 1, "Long-nine complete closure cumulative CPU budget exhausted")'),"budget guard exact source");
  need(controller.includes('require(exact_paths(self.inputs) == expected_inputs,'),"exact three direct Foundation input files");
  need(controller.includes('self.carrier_record = g.file_record(self.carrier_path, s["limits"]["carrier_max_bytes"])'),"whole-current-carrier identity protection");
  need(controller.includes('self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)'),"exact R95 inventory before any native");
  need(controller.includes('set(initial) == set(s["dependency_closure"]["initial_context_paths"])')&&controller.includes('len(initial) == 24 and len(self.objects) == 1'),"actual initial epoch1/24 guard");
  need(controller.includes('len(self.accepted) == 11 and len(self.objects) == 12 and len(final) == 35')&&controller.includes('len(self.stage_records) == 33 and all(r["status"] == "PASS" for r in self.stage_records)'),"full closure success12/35 and33 passes guard");
  need(controller.includes('for kind in ("compile", "replay", "audit"):')&&controller.includes('self.stage(number, kind, row, "NEW_SOURCE")'),"exact three-stage fresh loop");
  need(controller.includes('require(observations["compile"] == observations["audit"],'),"all queried source/audit axioms match");
  need(controller.includes('"fresh_context_modules": {m: self.accepted[m] for m in self.scope["dependency_closure"]["new_context_modules"]}')&&controller.includes('"fresh_target_modules": {m: self.accepted[m] for m in self.scope["dependency_closure"]["new_target_modules"]}'),"actual context/target maps reported separately");
  need(controller.includes('"partial_object_presence_is_not_acceptance": True')&&controller.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None'),"partial prefix is not full or autonomous admission");
  need(controller.includes('"FAILED_NO_FULL_LONG_NINE_CLOSURE_ACCEPTANCE"')&&controller.includes('"LONG_NINE_ELEVEN_MODULES_THIRTY_FULL_ENDPOINTS193_ACCEPTED"'),"honest success/failure states");
  need(controller.includes('len(self.raw_exporter.completed) == 211'),"complete211 raw export success requirement");
  need(exact(controller,'p196-root179-critical-ancestry3-foundation-authority-v1'),"historical Foundation schema unchanged by new component labels");
  need(!/https?:\/\/|requests\.|urllib|git push|gh run/.test(controller),"component has no downloader/provider/ref path");
  need(binding.schema==="p196-long-nine-complete-closure-run-binding-v1"&&binding.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION","inactive-only current binding");
  need(binding.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_SIX_TARGETS","exact future supplier mode");
  need(same(norm(binding.controller_record),input.selected.controller)&&same(norm(binding.scope_record),input.selected.scope),"inactive exact selected controller/scope");
  const nullKeys=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"];
  need(nullKeys.every(k=>binding[k]===null),"all14 current binding slots NULL");
  need(binding.provider_requests_by_component===0&&binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===0,"zero native/provider flags");
  need(controller.includes('and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_LONG_NINE_CLOSURE"'),"inactive state rejected before native work");
  const output=jsonOf(input.output_contract,"complete output contract"),api=jsonOf(input.api,"complete full API");
  need(same(input.selected.api,identity(input.api.body))&&same(input.selected.output_contract,identity(input.output_contract.body)),"selected API/contract identities");
  need(same(api.counts,scope.counts)&&api.full_interfaces.length===11,"literal API full scope");
  need(api.full_interfaces.every((r,i)=>same(r.full_statements,scope.targets[i].full_statements)),"all complete API headers and imported calls");
  need(output.full_success_raw_count===211&&output.full_success_raw_members.length===211&&new Set(output.full_success_raw_members).size===211,"211 unique native originals");
  const wanted=[];
  for(let n=1;n<=33;n++){const kind=["compile","replay","audit"][(n-1)%3],name=String(n).padStart(2,"0")+"-"+kind;for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])wanted.push("stages/"+name+"/"+tail);wanted.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
  for(const phase of ["before-native","after-native"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])wanted.push("stages/compiler-"+phase+"/"+tail);wanted.push("compiler-"+phase+".json");}
  wanted.push("long-nine-foundation-validation.json","long-nine-complete-closure-acceptance.json","attempt-result.json");
  need(same(output.full_success_raw_members,wanted),"exact211 native member map");
  need(scope.exporter_limits.raw_export_max_files===211&&scope.exporter_limits.raw_export_chunk_bytes===32768&&scope.exporter_limits.raw_export_wall_seconds===60,"bounded raw exporter211/32768/60s");
  need(output.current_output===null&&output.current_execution===null&&output.future_outer.controller===null,"future actual/outer output remains unbound");
  need(Object.values(output.operations).every(x=>x===0),"output contract makes no actual claim");
  const reconciliation=jsonOf(input.source_reconciliation,"whole source reconciliation");
  need(reconciliation.source_endpoint_scan.length===30&&reconciliation.imported_full_type_comparison.every(x=>x.exact_whitespace_normalized_type),"thirty source/header type comparisons retained");
  const finding=jsonOf(input.audit_call_finding,"original exact audit finding");
  need(finding.audit.git_blob==="92c8ab1356b6df69f62d01e7393f611baca74b0b"&&finding.other_audit_calls_with_literal_full_argument_lists===29,"original missing-eight-arguments finding preserved");
  need(reconciliation.current_native_context_authority===null&&reconciliation.current_execution===null,"reconciliation no actual promotion");
  return {
    schema:"p196-long-nine-complete-closure-source-checks-v1",
    status:"PASS_SOURCE_ONLY_11_FRESH_30_ENDPOINTS_193_ARGUMENTS_33_STAGES",
    check_count:checks.length,checks,
    selected:input.selected,
    source_input_identity:null,
    scope:{semantic_modules:12,fresh_context_modules:5,fresh_target_modules:6,full_endpoints:30,explicit_arguments:193,native_stages:33,parent:[1,2],initial:[1,24],final:[12,35],native_success_originals:211},
    inverse:{pairs:32,stages:68,positions:86,literal_pairs:27,complete_bodies:36},
    audit_repair:{source_changes:0,audit_changes:1,original:ar.original_audit.record,selected:ar.selected_audit.record,appended_arguments:ar.explicit_arguments},
    operations:{source_gate_invocations_this_call:1,native_processes:0,actual_or_synthetic_invocations:0,decoder_invocations:0,provider_original_requests:0,archive_requests:0,ref_mutations:0,old_gate_reexecutions:0},
    qualification:"Source-only preparation, including exact statement/import/full-call reconciliation. No Python or Lean controller execution and no current actual receipt fixture. Complete native acceptance remains unobserved and requires future Root-bound runtime/carrier/copy authority."
  };
}
