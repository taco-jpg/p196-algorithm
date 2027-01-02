function checkHeldNative38Type1ObserverPreparation(d,H){
 const checks=[];const ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);};
 const eq=(label,a,b)=>ck(label,H.equal(a,b));
 const read=(k)=>{const w=d[k];ck("whole wrapper "+k,w&&typeof w.raw==="string"&&w.pin);eq("whole identity "+k,H.textPin(w.raw),w.pin);return w;};
 try{
  for(const k of Object.keys(d))read(k);
  const m=JSON.parse(d.manifest.raw),p=JSON.parse(d.plan.raw),dep=JSON.parse(d.dependencies.raw),pool=JSON.parse(d.current_providers.raw),cur=JSON.parse(d.current_consumption.raw),iv=JSON.parse(d.inverse.raw),source=d.source.raw,old=d.historical_observer.raw;
  eq("current exact manifest",p.manifest,m);eq("current exact manifest pin",p.frozen.manifest,d.manifest.pin);
  for(const k of ["controller","workflow","publisher"])eq("frozen "+k,p.frozen[k],d[k].pin);
  eq("true unbound status",p.status,"UNBOUND_PREPARATION_NO_ACTUAL_OBSERVER_ENTRY");
  for(const k of ["expected_type_run","original_activation","expected_inventory","complete_member_readback","complete_member_paths"])eq("unassigned actual field "+k,p[k],null);
  for(const k of ["control_peer","release","activation"])eq("unassigned actual frozen field "+k,p.frozen[k],null);
  const map=JSON.parse(d.plan_input_map.raw),planInputs={};
  for(const [k,pin]of Object.entries(map.documents)){eq("exact plan input "+k,d[k].pin,pin);planInputs[k]=d[k];}
  eq("plan builder map",map.builder,d.plan_builder.pin);eq("plan output map",map.output,d.plan.pin);
  const generated=Function(d.plan_builder.raw+";return buildHeldNative38Type1ObserverPlan;")()(planInputs,H);
  eq("complete plan reproduced",generated,p);eq("complete plan bytes reproduced",H.textPin(JSON.stringify(generated,null,2)+"\n"),d.plan.pin);
  const cut=old.indexOf("const EXPECTED_HELD_TYPE1_PLAN=");
  ck("historical helper prefix exists",cut>0);eq("whole hashing and strict UTF8 helper prefix",source.slice(0,cut),old.slice(0,cut));
  eq("prefix exact recorded identity",iv.preserved_prefix,{start:0,end:cut,pin:H.textPin(old.slice(0,cut))});
  eq("inverse before",iv.before,d.historical_observer.pin);eq("inverse after",iv.after,d.source.pin);
  eq("inverse complete before text",iv.full_before,old);eq("inverse complete after text",iv.full_after,source);
  eq("one explicit whole function region",iv.regions.length,1);const r=iv.regions[0];
  eq("exact region endpoints",[r.start,r.end],[cut,old.length]);
  eq("exact region before",r.before,old.slice(cut));eq("exact region after",r.after,source.slice(cut));
  eq("whole forward reconstruction",old.slice(0,cut)+r.after,source);
  eq("whole reverse reconstruction",source.slice(0,cut)+r.before,old);
  ck("exact pinned plan constant",source.includes("const EXPECTED_HELD_TYPE1_PLAN="+JSON.stringify(d.plan.pin)+";"));
  Function(source+";return verifyHeldNative38Type1;");ck("whole source syntax parsed without entry",true);
  eq("sole observer function declaration reference",(source.match(/verifyHeldNative38Type1\(/g)||[]).length,1);
  ck("no transport or subject execution in observer",!/\b(?:fetch|XMLHttpRequest|require|process|subprocess|Popen|execSync|spawn|write_api|publish_blob|get_blob)\s*\(/.test(source));
  ck("exact original byte reader boundary",source.includes("await readMember(row.path,row.pin)")&&source.includes("raw instanceof Uint8Array")&&source.includes("bytesPin(raw),row.pin"));
  ck("unbound plan cannot enter",source.includes('eq("bound actual-origin plan",plan.status,"BOUND_ORIGINAL_TYPE_ONLY_EVIDENCE_PENDING_REVIEWED_OBSERVATION")'));
  for(const label of ["Root exact five authenticated document keys","Root full actual bytes ","all current member bytes read","old source original PASS identity ","old failed driver retained ","old source consumption remains closed ","whole original source bytes ","whole original failed driver bytes ","complete imported example literal ","unchanged held object mount only ","complete exact full-type command ","actual exact printed type axioms ","exact source/type origins and unchanged-object final receipt ","only current imported-type objects in current evidence","no unrelated type entries","no source consumption or process-entry artifacts","native success has two qualified final type gates"])ck("retained substantive gate "+label,source.includes(JSON.stringify(label)));
  ck("numeric runtime literal",source.includes('"/native311-runtime-"+R.id+"/lean-4.19.0-linux/bin/lean"')&&!source.includes("native381-runtime")&&!source.includes("native391-runtime"));
  ck("exact one-job command",source.includes('cmd,[root+suffix,"-j","1","-o",root+"/p196-held-native38-type1-"+R.id+"/"+objectPath,d.relative_source]'));
  eq("exact allowed axioms",p.allowed_axioms,["propext","Classical.choice","Quot.sound"]);
  ck("actual audit parser retained",source.includes(old.slice(old.indexOf(" const auditRows="),old.indexOf(" const mJSON="))));
  eq("exact limits",p.limits,m.limits);
  eq("prior provider count",pool.providers.length,203);
  eq("whole current203 authority",p.manifest.current_authority.providers,d.current_providers.pin);
  eq("whole current1146 authority",p.manifest.current_authority.consumption,d.current_consumption.pin);
  eq("current source-ledger count",cur.excluded_source_ids.length,1146);
  eq("two exact subject indices",m.subjects.map(s=>s.index),[0,1]);
  eq("no source count",[p.counts.new_sources,p.counts.source_consumption_delta],[0,0]);
  eq("two complete public types/audits",[p.counts.public_types,p.counts.ordered_audits],[2,2]);
  eq("source object bytes",m.subjects.reduce((n,s)=>n+s.held_object.bytes,0),2528296);
  for(const s of m.subjects){
   const i=s.index,e=s.complete_subject_evidence,f="source_"+i,dsc=s.corrected_type_descriptor,records=p.original_source_records;
   ck("held outside current providers "+i,!pool.providers.some(x=>x.module===s.module));
   ck("held source already consumed "+i,cur.excluded_source_ids.includes(s.source.git_blob));
   eq("corrected full driver identity "+i,d["driver_"+i].pin,s.corrected_driver);
   const driver=d["driver_"+i].raw;
   ck("full imported example literal "+i,driver.includes(s.complete_public_type.complete_imported_example));
   eq("source proof header exact "+i,H.textPin(records[f+"/SOURCE.lean.txt"].raw),s.source);
   eq("corrected driver audit exact "+i,[...driver.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(z=>z[1]),dsc.audits);
   eq("driver imports only own held module "+i,[...driver.matchAll(/^import\s+([^\s]+)/gm)].map(z=>z[1]),[s.module]);
   ck("defining namespace opening present "+i,driver.includes("open P196.OriginalForwardImage\n"));
   for(const row of e.original_members.filter(x=>!x.path.endsWith(".olean"))){eq("complete original record pin "+row.path,records[row.path].pin,row.pin);eq("complete original record bytes "+row.path,H.textPin(records[row.path].raw),row.pin);}
   const sr=JSON.parse(records[f+"/RECEIPT.json"].raw),q=JSON.parse(records[f+"/QUALIFIED_RECEIPT.json"].raw),tr=JSON.parse(records[f+"_public_types/RECEIPT.json"].raw);
   eq("original source PASS/object "+i,[sr.status,sr.exit_code,sr.candidate_object],["PASS",0,s.held_object]);
   eq("original type rejection retained "+i,[q.status,q.usable_fresh_object,tr.status,tr.source],["IMPORT_TYPE_AUDIT_REJECTED",false,"REJECTED",s.original_driver]);
   eq("original source complete authority record "+i,p.expected_source_authority.subjects[i].original_source_receipt,sr);
  }
  eq("all42 whole dependency rows",dep.providers.map(r=>r.original_qualification),dep.providers.map(r=>pool.providers[r.provider_index]));
  eq("copied42 count",p.expected_restore.providers.length,42);eq("copied bytes",p.expected_restore.object_bytes,38886464);
  const actuals={"actual_inputs_verified":"expected_inputs_verified","actual_source_authority":"expected_source_authority","actual_restore":"expected_restore","actual_runtime":"expected_runtime"};
  for(const [k,field]of Object.entries(actuals))eq("whole actual emitted shape "+field,JSON.parse(d[k].raw),p[field]);
  for(const status of ["TYPE_EXPLICIT_UNINVOKED","TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT","TYPE_PASS_FINAL_OBJECT_CUSTODY_UNRESOLVED","TYPE_TIMEOUT","TYPE_REJECTED","NO_TYPE_ENTRY_EVIDENCE"])ck("explicit partial disposition "+status,source.includes(JSON.stringify(status)));
  ck("unresolved suppresses candidate admission",source.includes("qualification_candidates:complete?candidates:[]"));
  ck("corrected API role explicit",source.includes("original_source_API:s.original_source_API")&&source.includes("corrected_type_contract:{contract:m.contract")&&!source.includes("source_API:s.API"));
  ck("unchanged ledger rather than source union",source.includes("current_excluded_source_count:1146")&&source.includes("source_consumption_delta:0"));
  const gate=JSON.parse(d.real_gate_result.raw);
  eq("real gate succeeded",[gate.status,gate.findings,gate.require_site_count,gate.unvisited_require_sites],["PASS",[],53,[]]);
  eq("real gate exact controller/manifest",[gate.controller,gate.manifest],[d.controller.pin,d.manifest.pin]);
  eq("real gate no source/type/main",[gate.controller_main_invocations,gate.source_compiler_invocations,gate.type_compiler_invocations],[0,0,0]);
  return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVER_PREPARATION_STATIC_CHECKS_V1",status:"PASS",comparisons:checks.length,findings:[],checks,
   source:d.source.pin,plan:d.plan.pin,whole_inverse:d.inverse.pin,whole_inputs:Object.keys(d).length,
   observer_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,adopter_invocations:0,
   qualification:"Pure source/metadata review. The whole observer function is parsed, never entered. Actual original metadata are compared only to frozen emitted shapes; no admission is performed."};
 }catch(error){return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVER_PREPARATION_STATIC_CHECKS_V1",status:"FAIL",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,error:String(error),observer_invocations:0};}
}