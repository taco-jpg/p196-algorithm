function checkNative2Template(input,H) {
  const checks=[];
  const C=(name,pass)=>checks.push({name,pass:!!pass});
  const EQ=(name,a,b)=>C(name,H.equal(a,b));
  const d=input.derivation.data,s=d.current_template_utf8,o=d.prior_whole_utf8;
  const table=input.actual91.data,adoption=input.adoption.data,ledger=input.current996.data;
  const expected={copied_providers:91,copied_object_bytes:52603848,new_sources:5,source_bytes:44705,drivers:5,driver_bytes:17802,public_types:16,ordered_audits:16};
  for(const k of ["derivation","actual91","adoption","current996"]) {
    EQ(k+" complete raw pin",H.textPin(input[k].raw),input[k].pin);
    EQ(k+" parsed whole document",JSON.parse(input[k].raw),input[k].data);
  }
  C("preparation status",d.status==="TEMPLATE_AWAITING_FINAL_TARGET_MANIFEST");
  C("template is not an entry authorization",d.no_native_entry===true);
  EQ("frozen five-source totals",d.counts,expected);
  EQ("complete donor bytes",H.textPin(o),d.prior_controller);
  C("exact seventeen ordered edits",d.complete_ordered_edits.length===17);
  let f=o;
  for(const [i,e] of d.complete_ordered_edits.entries()){
    C("forward edit occurrence "+i,f.split(e.before).length-1===(e.occurrences??1));
    f=f.split(e.before).join(e.after);
  }
  C("whole forward reconstruction",f===s);
  let r=s;
  for(const [i,e] of [...d.complete_ordered_edits.entries()].reverse()){
    C("reverse edit occurrence "+i,r.split(e.after).length-1===(e.occurrences??1));
    r=r.split(e.after).join(e.before);
  }
  C("whole donor reconstruction",r===o);
  C("one unresolved manifest binding",s.split("__FROZEN_NATIVE2_MANIFEST_PIN__").length===2);
  C("no other unresolved placeholders",!/__[^\s=]+__/.test(s.replace("__FROZEN_NATIVE2_MANIFEST_PIN__","").replaceAll("__file__","").replaceAll("__name__","").replaceAll("__main__","")));
  function section(t,name){const a=t.indexOf("def "+name+"(");C(name+" present",a>=0);const b=t.indexOf("\ndef ",a+1);return t.slice(a,b<0?t.length:b);}
  C("twenty-three inherited helper records",d.literal_helpers.length===23);
  C("twenty-two helper records declared literal",d.literal_helpers.filter(x=>x.literal).length===22);
  for(const h of d.literal_helpers){
    const before=section(o,h.name),after=section(s,h.name);
    EQ(h.name+" donor exact span",H.textPin(before),h.old_pin);
    EQ(h.name+" current exact span",H.textPin(after),h.new_pin);
    C(h.name+" only declared delta",h.literal?before===after:
      h.name==="write_api"&&after===before.replaceAll("finite196-native1","finite196-native2"));
  }
  const counts=JSON.parse(s.match(/^EXPECTED_COUNTS=(.+)$/m)[1]);
  EQ("controller totals literal",counts,expected);
  C("controller consumed count literal",s.includes("CURRENT_CONSUMED_COUNT=996"));
  EQ("actual91 authority pin",input.actual91.pin,d.current_actual91);
  EQ("adoption authority pin",input.adoption.pin,d.current_adoption);
  EQ("current996 authority pin",input.current996.pin,d.current996);
  C("actual91 schema",table.schema==="P196_ACTUAL91_QUALIFIED_PROVIDER_TABLE_V1");
  C("actual91 status",table.status==="ACTUAL_COMPLETE_FINITE196_NATIVE1_PARTITION_ADOPTED");
  EQ("table adoption",table.adoption,input.adoption.pin);
  EQ("table current consumption",table.current996,input.current996.pin);
  C("ninety-one complete provider records",table.providers.length===91);
  C("ninety-one unique provider modules",new Set(table.providers.map(p=>p.module)).size===91);
  C("exact object byte sum",table.providers.reduce((n,p)=>n+p.object.bytes,0)===52603848);
  C("table declared object total",table.counts.total_object_bytes===52603848);
  const names=new Set(table.providers.map(p=>p.module));
  for(const [i,p] of table.providers.entries()){
    C("provider "+i+" safe module",/^[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*$/.test(p.module));
    C("provider "+i+" closed imports",p.imports.every(x=>names.has(x)||["Std","Lean"].includes(x)));
    for(const role of ["source","object"]){
      const pin=p[role];
      C("provider "+i+" "+role+" complete pin",/^[0-9a-f]{40}$/.test(pin.git_blob)&&/^[0-9a-f]{64}$/.test(pin.sha256)&&Number.isInteger(pin.bytes)&&pin.bytes>=0&&pin.bytes<=64*1024**2);
    }
    C("provider "+i+" retained qualification",["status","kind","qualification"].some(k=>Object.prototype.hasOwnProperty.call(p,k)));
  }
  C("largest existing object remains within unchanged reader",Math.max(...table.providers.map(p=>p.object.bytes))===13922984);
  C("same 64MiB bound",section(s,"get_blob").includes('0<=pin["bytes"]<=64*1024**2'));
  C("same exact source/object byte checks",section(s,"restore_qualified").includes('check(dest.read_bytes(), p["object"], "Copied original qualified object")'));
  C("same complete present scope projection",section(s,"restore_qualified").includes('{k: p[k] for k in ("status", "kind", "qualification") if k in p}'));
  C("no binary/provider invocation added by edits",d.complete_ordered_edits.every(e=>!e.after.includes("subprocess.")&&!e.after.includes("Popen(")));
  C("native1 adoption status",adoption.status==="VERIFIED_COMPLETE_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS");
  C("native1 original run",adoption.origin.run_id===53120836710);
  C("native1 exact after count",adoption.provider_count_after_admission===91);
  EQ("native1 findings",adoption.findings,[]);
  C("four admissions and two rejections",adoption.source_and_type_admissions.length===4&&adoption.rejected_sources.length===2);
  C("no invented uninvoked",adoption.uninvoked.length===0);
  for(const a of adoption.source_and_type_admissions){
    const row=table.providers.find(p=>p.module===a.module);
    EQ(a.module+" admitted full provider",row,a);
  }
  C("current996 schema",ledger.schema==="P196_CURRENT_ORIGINAL996_CONSUMPTION_V1");
  C("current996 status",ledger.status==="ROOT_ADOPTED_CURRENT_EXACT996");
  EQ("current996 adoption",ledger.native1_adoption,input.adoption.pin);
  C("current996 exact size and uniqueness",ledger.count===996&&ledger.excluded_source_ids.length===996&&new Set(ledger.excluded_source_ids).size===996);
  EQ("entered exact current original partition",ledger.entered_native1,adoption.consumed);
  C("all six entered identities excluded",adoption.consumed.length===6&&adoption.consumed.every(x=>ledger.excluded_source_ids.includes(x.source.git_blob)));
  C("no ledger sort or reconstruction in new authority block",!d.complete_ordered_edits[7].after.includes("sorted(")&&d.complete_ordered_edits[7].after.includes('previous["excluded_source_ids"] =='));
  const activation=section(s,"activation_guard");
  C("sole first-attempt first-run activation retained",activation.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&activation.includes('os.environ["GITHUB_RUN_NUMBER"] == "1"'));
  C("sole activation-file child retained",activation.includes('[p["sha"] for p in commit["parents"]] == [a["stage_commit"]]')&&activation.includes('len(commit["files"]) == 1'));
  C("complete peer triple and zero findings retained",activation.includes('peer["subject"]["controller"] == a["controller"]')&&activation.includes('peer["subject"]["manifest"] == MANIFEST_PIN')&&activation.includes('peer["subject"]["workflow"] == a["workflow"] and peer["findings"] == []'));
  C("full current evidence publisher unchanged",section(s,"preserve_current_evidence")===section(o,"preserve_current_evidence").replaceAll("finite196-native1","finite196-native2").replaceAll("FINITE196_NATIVE1","FINITE196_NATIVE2"));
  return {schema:"P196_NATIVE2_TEMPLATE_DISTINCT_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS_TEMPLATE_ONLY_FINAL_BINDINGS_PENDING":"FINDINGS",
    subject:{template:H.textPin(s),donor:d.prior_controller,derivation:input.derivation.pin},
    comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,
    pending:["final frozen manifest","final executable manifest-pin substitution","workflow and publisher exact current bindings","five current source/API/driver/peer intake"],
    execution:{native:0,provider:0,source:0,actual_observer:0,original_endpoints:0}};
}