function reviewFixedSixCore(data, H) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
  function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
  const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const pin=(text,p,name)=>{
    const a=H.pin(text);
    check(name+".bytes",a.bytes===p.bytes);
    check(name+".sha256",a.sha256===p.sha256);
    check(name+".git",a.git_blob_sha1===(p.git_blob_sha1??p.git_blob));
  };
  const fwd=(text,ps,offsetKey)=>{
    for(const p of ps){const o=p[offsetKey];if(text.slice(o,o+p.before.length)!==p.before)throw Error("Delta offset mismatch "+o);text=text.slice(0,o)+p.after+text.slice(o+p.before.length);}return text;
  };
  const inverse=(text,ps,key)=>fwd(text,[...ps].reverse().map(p=>({...p,before:p.after,after:p.before})),key);
  const c=data.controller,b=data.baselineController,d=data.delta,scope=data.scope,contract=data.contract;
  check("controller.exact21forward",fwd(b,d.controller_exact_sequential_substitutions,"offset")===c);
  check("controller.exact21inverse",inverse(c,d.controller_exact_sequential_substitutions,"offset")===b);
  check("controller.alternate16forward",fwd(b,d.controller.patches,"offset_utf16")===c);
  check("controller.alternate16inverse",inverse(c,d.controller.patches,"offset_utf16")===b);
  check("workflow.exact3forward",fwd(data.baselineWorkflow,d.workflow.patches,"offset_utf16")===data.workflow);
  check("workflow.exact3inverse",inverse(data.workflow,d.workflow.patches,"offset_utf16")===data.baselineWorkflow);
  pin(b,d.controller.baseline,"baseline.controller");pin(c,d.controller.result,"current.controller");
  pin(data.workflow,d.workflow.result,"current.workflow");
  for(const name of Object.keys(d.metadata)){
    const m=d.metadata[name],texts=data.metadataPairs[name];
    pin(texts.before,m.baseline,"metadata."+name+".before");pin(texts.after,m.result,"metadata."+name+".after");
    check("metadata."+name+".forward",fwd(texts.before,m.patches,"offset_utf16")===texts.after);
    check("metadata."+name+".inverse",inverse(texts.after,m.patches,"offset_utf16")===texts.before);
  }
  check("functions.total33",Object.keys(data.currentDefs).length===33&&Object.keys(data.baseDefs).length===33);
  check("functions.unchanged28",data.functionBindings.unchanged_controller.length===28);
  for(const f of data.functionBindings.unchanged_controller){
    check("function."+f.name+".body",data.currentDefs[f.name]===data.baseDefs[f.name]);
    pin(data.currentDefs[f.name],f,"function."+f.name);
  }
  for(const f of data.functionBindings.changed_controller){
    pin(data.baseDefs[f.name],f.before,"changed."+f.name+".before");
    pin(data.currentDefs[f.name],f.after,"changed."+f.name+".after");
  }
  check("adapter.exact",data.adapter===data.baselineAdapter);
  check("continuation.exact",data.continuation===data.baselineContinuation);
  check("additionalReader.exact",data.reader===data.baselineReader);
  check("legacy.exact",data.legacy===data.baselineLegacy);
  const counts={new_module_count:6,new_endpoint_count:39,new_native_stages:18,old_module_count:15};
  for(const [k,v] of Object.entries(counts)){
    check("scope."+k,scope[k]===v);
    check("contract."+k,contract.counts[k]===v);
    check("project."+k,data.project[k]===v);
  }
  check("scope.status.unfrozen",scope.status==="UNFROZEN");
  for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])check("scope.null."+k,scope[k]===null);
  check("scope.cuts.pending",scope.cuts_custody_ready===false&&scope.additional_original_inputs_ready===false);
  check("scope.noOldCalls",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","accepted_dependency_native_calls"].every(k=>scope[k]===0));
  check("scope.targets.counts",scope.targets.length===6&&scope.targets.reduce((a,t)=>a+t.endpoints.length,0)===39);
  check("scope.targets.firstFivePreserved",eq(scope.targets.slice(0,5),data.baselineScope.targets));
  check("scope.targetDescriptor",H.sha256(H.utf8(JSON.stringify(sort(scope.targets))))===contract.target_descriptor_sha256);
  check("scope.targetDescriptor.controller",c.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
  check("scope.schedule",eq(scope.phase_schedule,scope.targets.map(t=>({module:t.module,stages:["compile","replay","audit"]}))));
  check("scope.strictCounters",scope.strict_compilations===6&&scope.official_same_object_replays===6&&scope.imported_audit_processes===6);
  check("controller.compileFlags",c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
  check("controller.resourceCaps",c.includes("CAP=8*1024**3\nBUDGET=1200\n"));
  check("controller.kernelReplay",c.includes('command=[self.checker,"-v",module]'));
  check("controller.noOldCompileSelection",scope.targets.every(t=>!data.project.old_modules.some(x=>x.module===t.module)));
  const m = /"modules":self\.accepted,"endpoint_count":(\d+),"explicit_imported_types":(\d+),\s*"strict_compilations":(\d+),"official_same_object_replays":(\d+),"imported_audit_processes":(\d+),\s*"native_processes":(\d+)/.exec(c);
  check("controller.finalReceiptCounters",!!m&&eq(m.slice(1).map(Number),[39,39,6,6,6,18]),m?m.slice(1).map(Number):"receipt not found");
  check("controller.actualStageRange",c.includes('str(index).zfill(2)+"-"+kind for index in range(1,7)'));
  check("controller.acceptedModuleCardinality",c.includes('assert len(self.accepted)==6 and set(self.accepted)==set(EXPECTED_MODULES)'));
  check("controller.collectSixAudits",c.includes("for index in range(1,7):"));
  check("controller.noCanonicalVerifier",!c.includes('["python","tools/verify.py"')&&c.includes('"canonical_verifier_invoked":False'));
  check("controller.nullTraceKey",c.includes('"trace":None,"canonical_replay_key":None'));
  check("controller.sourceFreeze",c.includes('git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()'));
  check("controller.failClosedCuts",c.includes('assert scope["cuts_custody_ready"] is True'));
  check("controller.allThirtyNineAuditCoverage",scope.targets.every(t=>t.endpoints.length===t.explicit_imported_types));
  const seen=new Set();
  for(const node of [...data.project.old_modules,...data.project.new_modules]){
    const deps=node.imports.filter(x=>x.startsWith("P196."));
    check("closure.edges."+node.module,eq(data.project.project_edges[node.module],deps));
    check("closure.order."+node.module,deps.every(x=>seen.has(x)));
    seen.add(node.module);
  }
  check("closure.projectOrder",eq([...seen],data.project.project_order));
  check("closure.unselectedNone",eq(data.project.unselected_dependencies,[])&&data.project.native_reexecution_of_old===0);
  for(const [role,p] of Object.entries(contract.roles)){
    pin(data.roles[role],p,"contract.role."+role);
  }
  const imports=s=>[...s.matchAll(/^\s*import (.+)$/gm)].map(m=>m[1].trim());
  const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const fullTypes=[];
  for(let i=0;i<6;i++){
    const t=scope.targets[i],x=data.targets[i],r=JSON.parse(x.review),baseName="target."+i;
    pin(x.source,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},baseName+".source");
    pin(x.audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},baseName+".audit");
    pin(x.review,t.original_source_review,baseName+".review");
    for(const role of ["source","audit","review"])check(baseName+".origin."+role,x.origins[role].exact_gate_copy===true);
    check(baseName+".imports",eq(imports(x.source),t.imports));
    check(baseName+".auditImport",eq(imports(x.audit),[t.module]));
    check(baseName+".sourcePrints",eq(prints(x.source),t.endpoints));
    check(baseName+".auditPrints",eq(prints(x.audit),t.endpoints));
    check(baseName+".schema",r.schema==="p196-independent-source-api-review-v1");
    check(baseName+".status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
    check(baseName+".reviewOrigin",r.reviewed_commit===t.source_origin_commit);
    check(baseName+".reviewModule",r.module===t.module&&eq(r.endpoints,t.endpoints));
    check(baseName+".reviewResults",r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false);
    check(baseName+".expandedAuditFlag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
    for(const role of ["source","audit"]){
      const p=r[role];
      check(baseName+".role."+role,p.commit===t[role+"_origin_commit"]&&p.path===t[role+"_origin_path"]&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob_sha1===t[role+"_git_blob"]);
    }
    const types={};
    for(const match of x.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){
      const name=t.module+"."+match[1],start=match.index+match[0].length,end=x.source.indexOf(":=",start);
      if(types[name]!==undefined)throw Error("duplicate theorem");
      types[name]=x.source.slice(start,end).trim();
    }
    const examples=[...x.audit.matchAll(/^example\b/gm)],expanded={};
    check(baseName+".publicSet",eq(Object.keys(types).sort(),[...t.endpoints].sort()));
    check(baseName+".exampleCount",examples.length===t.endpoints.length);
    for(let j=0;j<examples.length;j++){
      const start=examples[j].index+examples[j][0].length,end=x.audit.indexOf(":=",start),name=t.endpoints[j];
      expanded[name]=x.audit.slice(start,end).trim();
      check(baseName+".type."+name,types[name]===expanded[name]&&types[name]===r.full_public_types[name]&&types[name]===r.full_expanded_types[name]);
    }
    check(baseName+".reviewTypeMaps",eq(r.full_public_types,types)&&eq(r.full_expanded_types,expanded));
    fullTypes.push({module:t.module,full_public_types:types,full_expanded_types:expanded});
  }
  const order=data.incomingAdapter;
  check("incomingAdapter.forward",fwd(data.incomingOriginal,order.patches,"offset")===data.targets[0].review);
  check("incomingAdapter.inverse",inverse(data.targets[0].review,order.patches,"offset")===data.incomingOriginal);
  const original=JSON.parse(data.incomingOriginal),adapted=JSON.parse(data.targets[0].review);
  const comparable={...adapted};delete comparable.metadata_adapter;comparable.schema=original.schema;comparable.endpoints=original.endpoints;
  check("incomingAdapter.onlyDeclaredMetadata",eq(comparable,original));
  check("incomingAdapter.attributed",adapted.metadata_adapter.new_mathematical_checks===0&&adapted.metadata_adapter.new_native_calls===0&&adapted.metadata_adapter.original_report_preserved_verbatim===true);
  check("reader.noNativeSubprocess",!data.reader.includes("subprocess.Popen")&&!data.reader.includes("native_limits(")&&!data.reader.includes("checker,\"-v\""));
  check("reader.fixedCutsIdentity",data.reader.includes('"artifact_id":17876905939')&&data.reader.includes('"artifact_bytes":54774022'));
  check("reader.fixedCutsAcquisition",data.reader.includes('acquisitions={"prior":0,"current":1,"total":1}'));
  check("reader.chunkOnlyNoWhole",data.reader.includes('assert binding["path"] is None and binding["git_blob"] is None')&&data.reader.includes('assert binding["whole_blob_status"]=="ABSENT"'));
  check("reader.exact27parts",data.reader.includes('size=2097152 if index<26 else 248070'));
  check("reader.strictStoredPartPins",data.reader.includes('assert files[path]=={"bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"],'));
  check("reader.chunkZipDigest",data.reader.includes('assert sha256.hexdigest()==binding["sha256"]')&&data.reader.includes('assert git_sha1.hexdigest()==binding["computed_git_blob"]'));
  check("reader.memberSetJoin",data.reader.includes('assert set(bodies)==set(pins)|{"artifact-bindings.json"}'));
  check("reader.zipCaps",data.reader.includes('info.file_size<=64*1024**2')&&data.reader.includes('assert total<=256*1024**2'));
  check("reader.pathAndCrcChecks",data.reader.includes('assert name not in names;names.add(name)')&&data.reader.includes('data=archive.read(info)')&&data.reader.includes('assert not info.flag_bits&1'));
  check("reader.onlyOriginalPassingStageReuse",data.reader.includes('assert stage["status"]=="PASS" and stage["returncode"]==0')&&data.reader.includes('assert accepted["stage_receipts"]==receipts'));
  check("reader.originalPartialCohortPreserved",data.reader.includes('assert outcome["status"]==spec["original_cohort_status"]')&&data.reader.includes('assert spec["cohort_receipt"] is None'));
  check("reader.sourceObjectOnlyRestoration",data.reader.includes('for suffix,data in ((".lean",source),(".olean",obj)):'));
  check("reader.nullTraceKeyPreserved",data.reader.includes('"canonical_replay_key":None,"trace":None'));
  check("reader.noLedger",data.reader.includes('"unused_historical_modules_not_restored":True,"ledger_written":False'));
  return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,fullTypes};
}
