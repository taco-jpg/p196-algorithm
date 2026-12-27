function reviewFreebit55FixedCohortsSource(I,U) {
  "use strict";
  const checks=[],ok=(v,label)=>{if(!v)throw Error("Independent freebit source check failed: "+label);checks.push({check:label,pass:true});};
  const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
  const eq=(a,b,label)=>ok(stable(a)===stable(b),label);
  const pin=r=>{ok(r&&typeof r==="object","identity record present");if(r.bytes!==undefined&&r.size!==undefined)eq(r.bytes,r.size,"nonconflicting identity byte counts");return {bytes:r.bytes===undefined?r.size:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256};};
  const authBytes=(raw,r,label)=>{const a=U.rawIdentity(raw);eq(a.bytes,r.bytes===undefined?r.size:r.bytes,label+" bytes");eq(a.sha256,r.sha256,label+" SHA");if(r.git_blob||r.computed_git_blob)eq(a.computed_git_blob,r.git_blob||r.computed_git_blob,label+" Git");return a;};
  const auth=(body,r,label)=>authBytes(U.utf8Encode(body,33554432),r,label);
  const includes=(body,text,label)=>ok(body.includes(text),label);
  const count=(body,text)=>body.split(text).length-1;
  const sourcePins=["50864499c100ec0ca70d3ef40dcf54af139a8561","2670034f511240240802106ffd2a3dec26328f1d","8ade6612d268b071ba56e820982ca01d456c94ab","5517c6799bca8037f4b5fa1befd76761198a623a","326d61591477623776a28961356b11a95c041c88","06e14a58accf6654e54a5b02b28f4517b761e0b5","c3f1614498d3c8e4d15bf6011cdbdb8edd1fc8e1"];
  const auditPins=["1e82405c5ee161d0047a2190393bd74a3ccd95f2","75f101bd3202742d00af583ed90e42ef84001c78","e2ba8a0a172536cc4162f76c21d0c87edfb57d29","b99e28939647ab0bc14f7327bd3d4b2d0995c9f0","db60508453b3c2e3836f4c1f59cb5b93ec85cc15","61b4ccfef94de380cac44128908ce821f45bf177","443f08c1e4ced18bd2dd7fa05768bfdf12b4c937"];
  eq(I.schema,"p196-freebit55-fixed-cohorts-complete-source-input-v1","complete source input schema");
  for(const k of ["inverse","input_contract","output_contract","source_constructor","byte_utility"])auth(I[k].body,I[k].record,k);
  for(const k of ["manifest","closure","transfer","old_r95_scope","selected_audit_inverse","root711_index"])auth(I.prior[k].body,I.prior[k].record,"complete prior "+k);
  eq(pin(I.byte_utility.record).computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","literal byte utility");
  const V=JSON.parse(I.inverse.body),F={};
  eq(V.counts,{pairs:33,created_files:10,unchanged_files:23,stages:10,positions:10},"whole inverse declared scope");
  eq(Object.keys(V.body_pool).length,34,"full deduplicated body pool");
  for(const [key,p]of Object.entries(V.body_pool)){auth(p.body,p.record,"pool "+key);eq(key,p.record.computed_git_blob,"pool key identity");}
  eq(I.selected_files.length,33,"complete selected33 files");
  for(const r of I.selected_files){ok(!F[r.path],"unique selected path "+r.path);const p=V.body_pool[r.body_pool_key];ok(!!p,"complete selected body "+r.path);eq(pin(r.record),pin(p.record),"selected body pin "+r.path);F[r.path]=p;}
  eq(V.pairs.length,33,"all whole inverse pairs");
  let creations=0,copies=0;
  for(const p of V.pairs){
    const b=V.body_pool[p.before_body_key],a=V.body_pool[p.after_body_key];
    ok(!!b&&!!a,"both whole inverse bodies "+p.path);
    eq(pin(p.before),pin(b.record),"inverse before identity "+p.path);eq(pin(p.after),pin(a.record),"inverse after identity "+p.path);
    eq(a.body,F[p.path].body,"selected complete inverse after "+p.path);
    const stages=V.stages.filter(s=>s.path===p.path);let body=b.body;
    if(b.body===a.body){copies++;eq(stages.length,0,"literal copy has no edit stage "+p.path);}
    else{creations++;eq(b.body,"","new path absent before "+p.path);eq(stages.length,1,"one whole creation "+p.path);}
    for(const s of stages){
      eq(pin(s.before_record),pin(b.record),"stage before pin "+p.path);
      const old=V.body_pool[s.delete_body_key].body,insert=V.body_pool[s.insert_body_key].body;
      eq(s.before_length,body.length,"stage before length "+p.path);eq(s.insert_utf16_length,insert.length,"stage insertion length "+p.path);
      eq(body.slice(s.position,s.position+old.length),old,"exact removed bytes "+p.path);
      body=body.slice(0,s.position)+insert+body.slice(s.position+old.length);
      auth(body,s.after_record,"forward stage "+p.path);
      const restored=body.slice(0,s.position)+old+body.slice(s.position+insert.length);
      eq(restored,b.body,"whole reverse restoration "+p.path);
    }
    eq(body,a.body,"whole forward restoration "+p.path);
  }
  eq([creations,copies,V.stages.length],[10,23,10],"ten creations and23 literal copies");
  const common=F["cohort_runtime.py"].body,engine=F["helpers/standalone_gate.py"].body,exporter=F["helpers/export_stage_bytes.py"].body;
  eq(F["cohort_runtime.py"].record.computed_git_blob,"feb05e60936ff3eb93ebeee8880ee3a4c6b0548d","selected common controller");
  eq(F["helpers/standalone_gate.py"].record.computed_git_blob,"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","literal strict native helper");
  eq(F["helpers/export_stage_bytes.py"].record.computed_git_blob,"690777b2d99c3ea6284581dbe5f4f1c423d58e91","literal raw exporter");
  const scopes=Object.fromEntries(["suppliers","upstream31","fixed55"].map(n=>[n,JSON.parse(F[n+".scope.json"].body)]));
  const bindings=Object.fromEntries(["suppliers","upstream31","fixed55"].map(n=>[n,JSON.parse(F[n+".binding.inactive.json"].body)]));
  const base=JSON.parse(F["authority/actual362-root-admission.original.json"].body);
  const peer=JSON.parse(F["authority/actual362-peer-review.original.json"].body);
  eq(F["authority/actual362-root-admission.original.json"].record.computed_git_blob,"ba64e5dc0c7196fb483fede1bbab1b03849e79e3","admitted362 Root authority");
  eq(F["authority/actual362-peer-review.original.json"].record.computed_git_blob,"2dc466fdf2f93b41a6aae24dd1e85679b87c62e4","admitted362 independent authority");
  eq(base.accepted_context,{objects:34,files:89},"actual362 accepted complete34/89");
  eq(pin(base.independent_review),pin(F["authority/actual362-peer-review.original.json"].record),"Root to independent byte record");
  eq([base.canonical_ledger_written,base.canonical_replay_key],[false,null],"unchanged original no-ledger authority");
  const normalizedBase=Object.fromEntries(Object.entries(base.accepted_context_records).map(([p,r])=>[p,pin(r)]));
  eq(Object.keys(normalizedBase).length,89,"whole base89 retained");
  eq(Object.keys(normalizedBase).filter(p=>p.endsWith(".olean")).length,34,"whole base34 objects retained");
  const D=JSON.parse(I.prior.old_r95_scope.body),IC=JSON.parse(I.input_contract.body),OC=JSON.parse(I.output_contract.body),M=JSON.parse(I.prior.manifest.body),CL=JSON.parse(I.prior.closure.body);
  eq(CL.nodes,41,"existing complete41-module source closure");
  const expectedCounts={
    suppliers:{modules:2,endpoints:4,arguments:35,stages:4,initial_objects:36,initial_files:97,final_objects:36,final_files:97,source_compiles:0,new_mathematical_credit:0,prior:[]},
    upstream31:{modules:2,endpoints:2,arguments:31,stages:6,initial_objects:36,initial_files:101,final_objects:38,final_files:103,source_compiles:2,new_mathematical_credit:2,prior:["suppliers"]},
    fixed55:{modules:3,endpoints:3,arguments:55,stages:9,initial_objects:38,initial_files:109,final_objects:41,final_files:112,source_compiles:3,new_mathematical_credit:3,prior:["suppliers","upstream31"]}
  };
  let si=0;const statements=[],moduleRows=[],layout={},capsuleResults=[];
  let previousPaths=new Set(Object.keys(normalizedBase));
  for(const mode of ["suppliers","upstream31","fixed55"]){
    const S=scopes[mode],B=bindings[mode],C=expectedCounts[mode],front=F[mode+".py"].body,con=IC.cohorts[mode],out=OC.cohorts[mode];
    eq(S.schema,"p196-freebit55-fixed-cohort-scope-v1","fixed scope schema "+mode);eq(S.cohort,mode,"cohort identity "+mode);
    eq(S.counts,C,"exact cohort counts "+mode);
    eq(S.base_authority.schema,base.schema,"base schema "+mode);eq(S.base_authority.status,base.status,"base status "+mode);
    eq(S.base_authority.execution,base.execution,"base exact execution "+mode);
    eq(Object.fromEntries(Object.entries(S.base_context).map(([p,r])=>[p,pin(r)])),normalizedBase,"all89 original byte records "+mode);
    eq(S.runtime,D.runtime,"exact R95 runtime descriptor "+mode);
    eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"independent1200 group "+mode);
    eq(S.native_prior_debits,{wall_seconds:0,cpu_seconds:0},"separate prior0 "+mode);
    eq([S.limits.overall_wall_seconds,S.limits.overall_cpu_seconds,S.limits.virtual_memory_bytes,S.limits.per_audit_wall_seconds,S.limits.cleanup_wall_seconds,S.limits.threads],[1800,1800,8589934592,60,3,1],"unchanged strict native ceilings "+mode);
    ok(S.limits.one_cpu&&S.limits.default_stack_unchanged,"one CPU/default stack "+mode);
    eq(S.limits.carrier_max_bytes,17179869184,"finite source-only current carrier cap "+mode);
    eq([S.exporter_limits.raw_export_max_files,S.exporter_limits.raw_export_chunk_bytes,S.exporter_limits.raw_export_wall_seconds],[128,32768,60],"finite raw export "+mode);
    eq(S.infrastructure,[],"zero infrastructure build "+mode);
    eq(S.automatic_supplier_rebuild,false,"no automatic supplier recompile "+mode);
    eq(S.provider_requests_by_component,0,"no provider "+mode);eq(S.canonical_ledger_written,false,"no current ledger "+mode);
    for(const k of ["future_full34_authority","future_full93_authority","future_current_execution","future_carrier_authority"])eq(S[k],null,"future scope remains null "+mode+" "+k);
    for(const h of S.helpers)eq(pin(h.record),pin(F[h.path].record),"literal protected helper "+mode+" "+h.path);
    eq(Object.keys(S.prior_cohorts),C.prior,"exact predecessor cohorts "+mode);
    for(const prior of C.prior)eq(S.prior_cohorts[prior].targets,scopes[prior].targets,"literal prior target full interfaces "+mode+" "+prior);
    eq(B.state,"INACTIVE_NO_CURRENT_EXECUTION_OR_CARRIER","inactive state "+mode);eq(B.supplier_mode,"RESTORE_ONLY_NO_RECOMPILE","restore-only mode "+mode);
    for(const k of ["source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","input_custody_record","future_full34_authority","future_full93_authority"])eq(B[k],null,"all future binding fields "+mode+" "+k);
    for(const name of C.prior)eq(B.prior_cohorts[name],null,"future admission never invented "+mode+" "+name);
    eq(pin(B.controller_record),pin(F[mode+".py"].record),"entry pin "+mode);eq(pin(B.scope_record),pin(F[mode+".scope.json"].record),"scope pin "+mode);
    includes(front,F["cohort_runtime.py"].record.computed_git_blob,"entry authenticates complete common "+mode);
    includes(front,F[mode+".scope.json"].record.computed_git_blob,"entry authenticates exact scope "+mode);
    includes(front,'module.main("'+mode+'","'+mode+'.scope.json"',"entry selects only fixed cohort "+mode);
    eq(con.counts,C,"input counts "+mode);eq(out.counts,C,"output counts "+mode);
    eq(con.current_binding_template,B,"whole inactive input contract "+mode);
    let currentPaths=new Set(previousPaths),allArity=0,endpoints=0;
    for(const t of S.targets){
      eq(F[t.source.path].record.computed_git_blob,sourcePins[si],"fixed complete source "+t.module);
      eq(F[t.audit.path].record.computed_git_blob,auditPins[si++],"fixed complete audit "+t.module);
      auth(F[t.source.path].body,t.source,"source row "+t.module);auth(F[t.audit.path].body,t.audit,"audit row "+t.module);
      const src=F[t.source.path].body,aud=F[t.audit.path].body;
      eq([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports,"literal source imports "+t.module);
      eq([...aud.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[t.module],"literal imported audit "+t.module);
      eq([...aud.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.endpoints,"full audit axiom query set "+t.module);
      eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:t.module+"."+x[1]),t.source_axiom_endpoints,"source axiom query set "+t.module);
      eq(t.full_statements.map(s=>s.endpoint),t.endpoints,"full endpoint set "+t.module);
      eq((aud.match(/^example(?:\s|:)/gm)||[]).length,t.full_statements.length,"whole audit example count "+t.module);
      for(const s of t.full_statements){
        eq(count(src,s.public_header+" := by"),1,"entire public statement retained "+s.endpoint);
        eq(count(aud,s.full_header+s.header_delimiter),1,"entire imported header retained "+s.endpoint);
        eq(count(aud,s.full_call),1,"full imported caller retained "+s.endpoint);
        eq(s.argument_names.length,s.explicit_arguments,"ordered full binder count "+s.endpoint);
        statements.push(s);allArity+=s.explicit_arguments;endpoints++;
      }
      const old=CL.rows.find(r=>r.module===t.module);ok(!!old,"existing selected source closure row "+t.module);
      eq(pin(old.effective),pin(t.source),"source unchanged from source-reviewed closure "+t.module);
      eq(t.imports,old.imports,"source imports unchanged from closure "+t.module);
      ok(!previousPaths.has(t.context_object),"target object absent from prerequisite path set "+t.module);
      for(const p of [t.context_source,t.context_audit]){ok(!currentPaths.has(p),"target text is a new context leaf "+p);currentPaths.add(p);}
      if(mode==="suppliers"){currentPaths.add(t.context_object);currentPaths.add(t.context_object.replace(/\.olean$/,".ilean"));}
      moduleRows.push({cohort:mode,module:t.module,source:pin(t.source),audit:pin(t.audit),imports:t.imports,full_arguments:t.full_statements.map(s=>s.explicit_arguments)});
    }
    eq([allArity,endpoints],[C.arguments,C.endpoints],"complete cohort caller totals "+mode);
    eq([currentPaths.size,[...currentPaths].filter(p=>p.endsWith(".olean")).length],[C.initial_files,C.initial_objects],"derived context installation counts "+mode);
    for(const t of S.targets)currentPaths.add(t.context_object);
    eq([currentPaths.size,[...currentPaths].filter(p=>p.endsWith(".olean")).length],[C.final_files,C.final_objects],"derived final path counts "+mode);
    layout[mode]={parent_files:previousPaths.size,initial_files:C.initial_files,final_files:currentPaths.size,initial_objects:C.initial_objects,final_objects:C.final_objects};previousPaths=currentPaths;
    const kinds=mode==="suppliers"?["replay","audit"]:["compile","replay","audit"];
    const stages=S.targets.flatMap((t,i)=>kinds.map((kind,j)=>({name:String(i*kinds.length+j+1).padStart(2,"0")+"-"+kind,module:t.module,kind})));
    eq(out.stages.map(s=>({name:s.name,module:s.module,kind:s.kind})),stages,"exact stage order "+mode);
    const raw=[];
    for(const phase of ["before-native","after-native"]){raw.push("compiler-"+phase+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/compiler-"+phase+"/"+tail);}
    raw.push("freebit-parent-validation.json","freebit-cohort-acceptance.json","attempt-result.json");
    for(const stage of stages){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+stage.name+"/"+tail);raw.push("stage-inputs/"+stage.name+".json","stage-results/"+stage.name+".json");}
    eq(out.success_native_raw_members.slice().sort(),raw.slice().sort(),"complete independently derived raw original member set "+mode);
    eq([out.success_count,new Set(raw).size],[C.stages*6+13,C.stages*6+13],"bounded raw37/49/67 "+mode);
    ok(out.success_count<=S.exporter_limits.raw_export_max_files,"all originals fit finite export count "+mode);
    for(const k of ["current_execution","current_artifact","current_binding_record","observed_chunks","observed_empty_streams","observed_new_object_identities"])eq(out[k],null,"prospective output remains null "+mode+" "+k);
  }
  eq(si,7,"all seven selected modules covered");
  const S=scopes.suppliers;
  const foundationSource="P196/Foundations/LychrelDigitSums.lean",foundationObject="P196/Foundations/LychrelDigitSums.olean";
  eq(pin(S.target_foundation.source),pin(S.base_context[foundationSource]),"target Foundation source in exact admitted base");
  eq(pin(S.target_foundation.object),pin(S.base_context[foundationObject]),"target Foundation object in exact admitted base");
  for(const t of S.targets){
    const r=S.supplier_records[t.module],cap=JSON.parse(F[r.capsule_path].body),authority=JSON.parse(F[r.authority_path].body);
    auth(F[r.capsule_path].body,r.capsule_record,"whole supplier capsule "+r.name);auth(F[r.authority_path].body,r.authority_record,"whole supplier authority "+r.name);
    eq(authority.status,r.authority_status,"genuine historical status "+r.name);
    const members=Array.isArray(cap.files)?cap.files.map(v=>[v.path,v.content,v.identity,v.encoding]):Object.entries(cap.files).map(([p,v])=>[p,v.base64,v.record,"base64"]);
    eq(new Set(members.map(v=>v[0])).size,members.length,"unique complete capsule paths "+r.name);
    eq(members.map(v=>v[0]).sort(),Object.keys(r.capsule_members).sort(),"complete supplier member set "+r.name);
    const identities={};let sourceText=null;
    for(const [p,b64,rec,encoding]of members){
      eq(encoding,"base64","original member encoding "+r.name+" "+p);
      ok(!p.startsWith("/")&&!p.split("/").some(x=>x===".."||x===""||x==="."),"safe original member "+r.name+" "+p);
      const raw=U.decodeCanonicalBase64(b64),actual=authBytes(raw,rec,"original capsule member "+r.name+" "+p);
      authBytes(raw,r.capsule_members[p],"selected capsule member "+r.name+" "+p);
      identities[p]=actual;if(p===r.source_member)sourceText=U.utf8Decode(raw);
    }
    eq(identities[r.object_member],pin(r.object),"exact supplied object "+r.name);
    eq(identities[r.ilean_member],pin(r.ilean),"exact supplied ilean "+r.name);
    if(r.source_member!==null)eq(sourceText,F[t.source.path].body,"copied historical source exact "+r.name);
    if(r.name==="historical239"){
      eq(cap.accepted_key,r.historical_key,"genuine old239 key retained");eq([cap.new_ledger_entries,cap.new_mathematical_credit],[0,0],"copy itself supplies no new credit");
      eq(cap.module,t.module,"historical239 module");eq(cap.status,"EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE","copy-only status preserved");
      eq(r.foundation_object_equal,true,"historical239 Foundation comparison explicit");
      eq([r.historical_foundation.bytes,r.historical_foundation.sha256],[S.target_foundation.object.bytes,S.target_foundation.object.sha256],"historical239 exact Foundation bytes/hash");
    }else{
      eq(cap.run_id,r.prior_run,"genuine N1 run");eq(cap.stage_id,"01-compile","N1 original compile capsule");
      eq(authority.module,t.module,"N1 admitted module");
      eq(pin(authority.source_identity),pin(t.source),"N1 accepted source");
      eq(pin(authority.audit_identity),pin(t.audit),"N1 accepted full17 audit");
      eq(r.foundation_object_equal,false,"N1 Foundation mismatch remains explicit");
      ok(r.historical_foundation.sha256!==S.target_foundation.object.sha256&&r.historical_foundation.bytes!==S.target_foundation.object.bytes,"N1 Runtime36 object is distinct from target R95");
    }
    eq([r.source_compile,r.automatic_rebuild,r.current_transfer_acceptance],[false,false,null],"no supplier recompile or invented current transfer "+r.name);
    capsuleResults.push({module:t.module,name:r.name,member_count:members.length,object:pin(r.object),ilean:pin(r.ilean),historical_key:r.historical_key,foundation_object_equal:r.foundation_object_equal,current_transfer_acceptance:null});
  }
  const boundaries=[
    ['def transfer_stage(self,number,kind,row):','separate bounded transfer method'],
    ['kind in ("replay","audit")','supplier kinds exclude compile'],
    ['kinds = ("replay","audit") if self.mode_name == "suppliers" else ("compile","replay","audit")','literal branch stage counts'],
    ['require(error is None, "Supplier incompatibility/failure retained; automatic rebuild is forbidden")','incompatible N1 cannot trigger rebuild'],
    ['"source_compilations":0 if self.mode_name == "suppliers" else 1','zero supplier source compile credit'],
    ['"new_mathematical_credit":0 if self.mode_name == "suppliers" else len(row["endpoints"])','zero supplier new mathematical credit'],
    ['receipt["restored_parent_context"]','prior original parent epoch retained'],
    ['byte_map(self.context_snapshot()) == expected_final','current restoration checks complete byte identities'],
    ['previous["admitted"] is True','later cohorts require explicit Root bound admission'],
    ['previous["new_execution_requested"] is False','no predecessor native rerun'],
    ['for field in ("acceptance_record","root_admission_record","independent_review_record")','all prior authority records bound'],
    ['all(r["status"] == "PASS" for r in receipt["stage_records"])','prior incomplete native cohort rejected'],
    ['self.remaining()','actual group accounting invoked'],
    ['self.scope["native_group_caps"]["wall_seconds"]','per-cohort wall budget'],
    ['self.scope["native_group_caps"]["cpu_seconds"]','per-cohort CPU budget'],
    ['self.protected_unchanged(full=True)','all original inputs and runtime reauthenticated'],
    ['all(final[p] == old for p,old in self.parent_snapshot.items())','exact installed parent epoch invariant'],
    ['require(not self.export_errors and not self.raw_exporter.missing_members','complete raw export prerequisite'],
    ['"object_presence_is_not_acceptance":True','partial object status is qualified'],
    ['"canonical_replay_key":None,"ledger_written":False','no fabricated current replay ledger'],
    ['"historical_ledger_installed_as_current":False','old key is historical only'],
    ['self.observed_compiler("before-native")','actual compiler before'],
    ['self.observed_compiler("after-native")','actual compiler after'],
    ['require(observations["compile"] == observations["audit"]','new source/full audit axioms agree'],
    ['self.export("stage",name)','attempted-stage complete original export'],
    ['exact_files(base_root) == set(s["base_context"])','whole base file closure enforced'],
    ['self.carrier_record = g.file_record','whole local carrier identity protected']
  ];
  for(const [span,label]of boundaries)includes(common,span,label);
  for(const method of ["process","child_limits","stage","compiler_observation","direct_dependencies","protected_unchanged","context_snapshot"])ok(!new RegExp("^    def "+method+"\\(","m").test(common),"inherited native method unchanged "+method);
  for(const word of ["urllib","requests.","urlopen(","subprocess.","CompactInput(","validate_current291("])ok(!common.includes(word),"no added downloader/old restore "+word);
  includes(engine,'["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]',"strict literal inherited Lean flags");
  includes(engine,'Fresh dependency not fully accepted',"same-cohort dependency requires full acceptance");
  includes(exporter,'ORIGINAL18_NATIVE_RAW_BEGIN',"literal raw framing");
  const actual=scopes.fixed55.targets[2],body=F[actual.source.path].body,proof=body.slice(body.lastIndexOf(" := by"));
  const witnessNames=["d","p","e","f","q","v","V","a","b","c","h","i","u","U"];
  const obtain=proof.match(/obtain ⟨(d,[\s\S]*?)⟩ := hSelected/),ret=proof.match(/exact ⟨([\s\S]*?)⟩\n\n#print/);
  ok(!!obtain&&!!ret,"complete same-witness constructor/extraction available");
  const names=s=>s.split(",").map(x=>x.trim()).filter(x=>witnessNames.includes(x));
  eq(names(obtain[1]),witnessNames,"all14 selected existential witnesses extracted");
  eq(names(ret[1]),witnessNames,"identical14 witnesses returned in order");
  includes(body,"Canonical (orbit 196 ((t-18)-3)) v V","v original physical t-21 row");
  includes(body,"Canonical (orbit 196 (t-22)) u U","u distinct original t-22 predecessor");
  includes(body,"nextColumns (columnSum u U) U j = columnSum v V j","actual finite-domain u-to-v join");
  includes(body,"[10,4+9*a,7+9*b,4,9,18,9]","whole correlated target seven-cell prefix");
  includes(proof,"(columnSum u U) (columnSum v V) U V a b","generic application preserves physical argument order and bits");
  eq(M.physical_row_distinction.same_witnesses_reused,true,"existing witness reuse authority");
  eq(M.physical_row_distinction.independent_reclassification_of_u_using_v_head,false,"v head is not reassigned to u");
  for(let n=0;n<3;n++){
    const t=scopes.fixed55.targets[n],old=M.fixed_endpoints[n];
    eq(pin(t.source),pin(old.source),"fixed55 original source unchanged "+t.module);
    eq(pin(t.audit),pin(old.execution_audit),"fixed55 selected complete audit unchanged "+t.module);
    eq(t.full_statements[0].argument_names,old.arguments.map(a=>a.name),"all fixed original ordered caller names "+t.module);
    eq(t.full_statements[0].explicit_arguments,old.arity,"all fixed original full arities "+t.module);
  }
  for(const k of ["runtime_executed","actual_verifier_executed","synthetic_observed_fixture_created"])eq(I[k],false,"source-only "+k);
  for(const k of ["provider_requests","archive_requests","log_requests","ref_changes"])eq(I[k],0,"no current operation "+k);
  for(const k of ["author643_reexecuted","peer83_reexecuted","root711_reexecuted"])eq(I.prior[k],false,"old suite not executed "+k);
  for(const k of ["future_current_execution","future_current_carrier","future_full34_authority","future_full93_authority"])eq(I[k],null,"no future observed authority "+k);
  return {
    schema:"p196-freebit55-independent-source-review-checks-v1",
    status:"PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_TRANSFER_AND_NEW_COHORTS_PENDING",
    checks,check_count:checks.length,selected_common:F["cohort_runtime.py"].record,
    cohorts:expectedCounts,context_path_derivations:layout,
    complete_public_statements:statements,literal_module_records:moduleRows,
    actual362_authority:{root:F["authority/actual362-root-admission.original.json"].record,peer:F["authority/actual362-peer-review.original.json"].record,original_accepted_epoch:base.accepted_context_records,normalized_byte_map:normalizedBase},
    suppliers:capsuleResults,
    full_inverse:{record:I.inverse.record,pairs:33,creations:10,literal_copies:23,stages:10,positions:10},
    output_contract:I.output_contract.record,raw_member_counts:{suppliers:37,upstream31:49,fixed55:67},
    source_claim_boundary:{same_witnesses:witnessNames,target:"v = orbit196(t-21)",predecessor:"u = orbit196(t-22)",generic_actual_application:"(columnSum u U) (columnSum v V) U V a b",no_extra_original18_premise:true,no_actual196_occurrence_or_global_invariant_inferred:true},
    current_execution:null,current_carrier:null,transfer_acceptance:null,
    operations:{author1002_reruns:0,old643_83_711_reruns:0,Python_or_Lean_execution:0,provider_or_original_requests:0,actual_or_synthetic_fixture_invocations:0,ref_changes:0},
    authorship_disclosure:"This reviewer authored earlier admitted-parent components and reviewed original362 evidence, and supplied historical independent source reviews used in the lineage. Zero authored this new common controller and three fixed cohort scopes. The present review checks source/data/interface boundaries, not a repeated mathematical or native proof."
  };
}
