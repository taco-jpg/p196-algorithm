return function reviewCanonicalConsumers(H,R,priorPeer) {
  const rows=[];
  const add=(id,pass)=>rows.push({id,pass:pass===true});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  const d=JSON.parse(R.delta),producerDelta=JSON.parse(R.producer_delta);
  const expected={
    intake:[
      {before:'s.command.at(-1)===module+(i===0?"":"Audit")+".lean"',after:'s.command.at(-1)===objectModulePath+(i===0?"":"Audit")+".lean"'},
      {before:'const raw=cf["source/"+module+suffix+".txt"];',after:'const raw=cf["source/"+objectModulePath+suffix+".txt"];'},
      {before:'oneBySuffix(leaf[0].protected_before,"/source/"+module+suffix)',after:'oneBySuffix(leaf[0].protected_before,"/source/"+objectModulePath+suffix)'}
    ],
    publisher:[
      {before:'const module=a.module,obj=d.files.find',after:'const module=a.module,modulePath=module.split(".").join("/"),obj=d.files.find'},
      {before:'for(const s of [".lean","Audit.lean"])add("source/"+module+s,cf["source/"+module+s+".txt"]);',after:'for(const s of [".lean","Audit.lean"])add("source/"+modulePath+s,cf["source/"+modulePath+s+".txt"]);'},
      {before:'const source=H.fingerprint(cf["source/"+module+".lean.txt"]),audit=H.fingerprint(cf["source/"+module+"Audit.lean.txt"]);',after:'const source=H.fingerprint(cf["source/"+modulePath+".lean.txt"]),audit=H.fingerprint(cf["source/"+modulePath+"Audit.lean.txt"]);'}
    ]
  };
  for(const kind of ["intake","publisher"]) {
    const baseline=R[kind+"_baseline"],candidate=R[kind],edits=d[kind].edits;
    add(kind+":baseline whole pin",pinEq(H.fingerprint(baseline),d[kind].baseline));
    add(kind+":candidate whole pin",pinEq(H.fingerprint(candidate),d[kind].candidate));
    add(kind+":three intended expression spans",eq(edits,expected[kind]));
    let forward=baseline;
    for(let i=0;i<edits.length;i++){
      const e=edits[i];
      add(kind+":forward unique "+i,forward.split(e.before).length-1===1);
      forward=forward.replace(e.before,e.after);
    }
    add(kind+":whole forward",forward===candidate);
    let inverse=candidate;
    for(let i=edits.length-1;i>=0;i--){
      const e=edits[i];
      add(kind+":inverse unique "+i,inverse.split(e.after).length-1===1);
      inverse=inverse.replace(e.after,e.before);
    }
    add(kind+":whole inverse",inverse===baseline);
    let parses=false;
    try { new Function(candidate); parses=true; } catch (_) {}
    add(kind+":JavaScript definition parses without invocation",parses);
  }
  add("prior23/7 authority descriptor reused",priorPeer.comparisons===23&&priorPeer.assessments===7&&priorPeer.failed===0);
  add("prior selected intake is exact baseline",pinEq(priorPeer.candidate,d.intake.baseline));
  add("six total consumer edits",d.intake.edits.length+d.publisher.edits.length===6);
  add("prior canonical object variable exact",R.intake.includes('objectModulePath=module.split(".").join("/")'));
  add("prior before object identity gate retained",R.intake.includes('oneBySuffix(s.protected_before,"/objects/"+objectModulePath+".olean")'));
  add("prior after object identity gate retained",R.intake.includes('oneBySuffix(s.protected_after,"/objects/"+objectModulePath+".olean")'));
  add("exact intake variable occurrence count",R.intake.split("objectModulePath").length-1===6);
  add("exact publisher variable occurrence count",R.publisher.split("modulePath").length-1===5);
  add("no old intake dotted source lookup",!R.intake.includes('cf["source/"+module+suffix+".txt"]'));
  add("no old publisher dotted source lookup",!R.publisher.includes('cf["source/"+module+'));
  const retainedIntake=[
    'fp.bytes===p[0]&&fp.sha256===p[1]&&actual.bytes===p[0]&&actual.sha256===p[1]&&actual.permissions===292',
    '["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]',
    's.query_status==="PASS_ALL_ORDERED_QUERIES"',
    '["propext","Classical.choice","Quot.sound"].includes(x)',
    's.protected_unchanged===true&&eq(s.protected_before,s.protected_after)',
    'exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"'
  ];
  retainedIntake.forEach((s,i)=>add("unchanged intake gate "+i,R.intake.includes(s)&&R.intake_baseline.includes(s)));
  const retainedPublisher=[
    'a.root_independent_checks.some(x=>!x.pass)',
    'throw Error("Duplicate charge or admission")',
    'all_leaf_seconds_included_not_added_separately:true',
    'raw!==rec.body',
    'add("LEAN_VERIFICATION.redacted.json",raw)',
    'fullInterfaces.length!==t.literal_declarations',
    'exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"'
  ];
  retainedPublisher.forEach((s,i)=>add("unchanged publisher gate "+i,R.publisher.includes(s)&&R.publisher_baseline.includes(s)));
  add("selected producer whole Git pin",H.fingerprint(R.producer).git_blob_sha1==="3e5ff77cd8fb095fdf36967c8a189c9d963c2f93");
  add("producer delta whole Git pin",H.fingerprint(R.producer_delta).git_blob_sha1==="4300001fd8feba8b571bde3dc91c29258b2dfdc7");
  add("consumer joins selected producer pin",d.producer_delta.selected_runner===H.fingerprint(R.producer).git_blob_sha1);
  add("consumer joins producer delta pin",d.producer_delta.git_blob_sha1===H.fingerprint(R.producer_delta).git_blob_sha1);
  add("producer module path contract present",R.producer.includes('return Path(*name.split(".")).with_suffix(suffix)'));
  const contractLabels=["canonical_source_and_audit_materialization","canonical_archived_source_path","canonical_compile_argv","canonical_audit_argv","canonical_final_source_integrity"];
  for(const label of contractLabels) {
    const es=producerDelta.edits.filter(e=>e.label===label);
    add("selected producer contract:"+label,es.length===1&&R.producer.includes(es[0].after));
  }
  add("saved path-example identities retained without execution",eq(d.cases.map(x=>x.module),[
    "OneEightLow111FourLowerFiniteExit",
    "P196.Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore",
    "P196.Direct196Nongrowth.KFourUnitFourASevenP22Physical"
  ]));
  add("delta states no source/audit body change",d.source_and_audit_bytes_changed===false);
  add("delta states no accounting/flag/query change",d.accounting_rule_changes===0&&d.command_flags_or_query_gate_changes===0);
  return {
    schema:"p196-cap-canonical-source-consumer-current-comparisons-v1",
    comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,
    scope:"Current six-span consumer delta and selected producer path-contract join only. Prior23/7 reused. Producer390 review remains separate authority.",
    execution:{consumer_functions:0,publisher:0,native:0,provider:0,author_examples:0,old_suites:0,ref_mutations:0},
    parser_note:"new Function constructs definitions solely for syntax validation; neither returned function is invoked."
  };
};