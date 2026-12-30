function auditNativeBatch(inputs) {
  const {index,batch,subjects,providers,files,sha256Text,nativeRun,nativeJob,nativeHead}=inputs;
  const checks=[],bad=[];
  const canonical=v=>JSON.stringify(v,(k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
  const equal=(a,b)=>canonical(a)===canonical(b);
  const check=(name,ok,details)=>{const x={name,ok:!!ok};if(details!==undefined)x.details=details;checks.push(x);if(!ok)bad.push(x);};
  const bytes=s=>encodeURIComponent(s).replace(/%[0-9A-F]{2}/g,"_").length;
  const pins=index.files,byPath=new Map(pins.map(x=>[x.path,x]));
  check("unique indexed paths",byPath.size===pins.length);
  check("source count",batch.selected_source_count===subjects.length);
  check("accepted provider invocations zero",batch.accepted_provider_invocations===0);
  check("automatic reentry disabled",batch.automatic_reentry_allowed===false);
  const byBlob=new Map(subjects.map((x,i)=>[x.source.git_blob,{...x,index:i}]));
  const dispositions=new Map(),passProviders=[],available=new Set(providers.map(x=>x.module));
  const originals=files;
  function read(path){const pin=byPath.get(path),raw=originals[path];check("file exists "+path,!!pin&&typeof raw==="string");if(!pin||typeof raw!=="string")throw Error("Missing exact file "+path);check("bytes "+path,bytes(raw)===pin.bytes);check("sha256 "+path,sha256Text(raw)===pin.sha256);return {raw,pin};}
  function readJSON(path){const got=read(path);return {...got,obj:JSON.parse(got.raw)};}
  for(const result of batch.results) {
    const subject=byBlob.get(result.source?.git_blob);
    check("known result "+result.module,!!subject);
    if(!subject)continue;
    const pos=subject.index,prefix="originals/source_"+pos+"/";
    check("unique consumed source "+pos,!dispositions.has(pos));
    check("result module "+pos,result.module===subject.module);
    check("result source pin "+pos,equal(result.source,subject.source));
    check("one original invocation "+pos,result.original_invocations===1);
    check("no supplier replay "+pos,result.accepted_provider_invocations===0);
    const consumed=readJSON(prefix+"SOURCE_CONSUMED.json").obj;
    const receipt=readJSON(prefix+"RECEIPT.json");
    const source=read(prefix+"SOURCE.lean.txt");
    const stdout=read(prefix+"STDOUT.txt"),stderr=read(prefix+"STDERR.txt");
    check("consumed-before-entry "+pos,consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
    check("exact consumed target "+pos,equal(consumed.target,subjects[pos]));
    check("source bytes bound "+pos,source.pin.git_blob===subject.source.git_blob&&source.pin.bytes===subject.source.bytes&&source.pin.sha256===subject.source.sha256);
    check("no placeholders in source "+pos,!/\b(?:sorry|admit|native_decide)\b/.test(source.raw)&&!/(?:^|\n)\s*(?:unsafe\s+)?axiom\s/.test(source.raw));
    check("batch agrees with original receipt "+pos,equal(receipt.obj,result));
    for(const [name,got]of [["stdout",stdout],["stderr",stderr]])check(name+" receipt pin "+pos,result[name]?.bytes===got.pin.bytes&&result[name]?.sha256===got.pin.sha256);
    const parsed=[...stdout.raw.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(m=>({declaration:m[1],axioms:m[2]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[]}));
    const rec={index:pos,module:subject.module,source:subject.source,status:result.status,receipt:receipt.pin,stdout:stdout.pin,stderr:stderr.pin,audits:parsed,whole_adopted:false};
    if(result.status==="PASS"){
      check("PASS exit zero "+pos,result.exit_code===0);
      check("PASS object marked adoptable "+pos,result.adoptable_object===true&&!!result.candidate_object);
      check("PASS no stderr "+pos,stderr.pin.bytes===0);
      check("PASS ordered requested audits "+pos,JSON.stringify(parsed.map(x=>x.declaration))===JSON.stringify(subject.audits));
      check("PASS allowed kernel axioms "+pos,parsed.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
      check("PASS no error diagnostics "+pos,!/(?:^|\n)[^\n]*\berror:/.test(stdout.raw)&&!stdout.raw.includes("sorryAx"));
      check("PASS imports available "+pos,subject.imports.every(m=>available.has(m)||m==="Lean"||m==="Std"));
      const object=byPath.get(prefix+subject.module.split(".").pop()+".olean");
      check("PASS exact object pin "+pos,!!object&&object.git_blob===result.candidate_object?.git_blob&&object.bytes===result.candidate_object?.bytes&&object.sha256===result.candidate_object?.sha256);
      if(object){const pin={git_blob:object.git_blob,bytes:object.bytes,sha256:object.sha256};passProviders.push({module:subject.module,source:subject.source,imports:subject.imports,object:pin,destination:subject.module.replaceAll(".","/")+".olean",provider:{kind:"direct_authenticated_git_blob",object_blob:object.git_blob,receipt:{git_blob:receipt.pin.git_blob,bytes:receipt.pin.bytes,sha256:receipt.pin.sha256},receipt_mode:"native",adoptable_object_required:true,original_run:nativeRun,original_job:nativeJob}});available.add(subject.module);rec.whole_adopted=true;}
    }else check("non-PASS not adopted "+pos,result.adoptable_object===false);
    dispositions.set(pos,rec);
  }
  for(const blob of batch.uninvoked){const s=byBlob.get(blob);check("known uninvoked "+blob,!!s);if(!s)continue;check("uninvoked disjoint "+s.index,!dispositions.has(s.index));check("uninvoked no consumption record "+s.index,!byPath.has("originals/source_"+s.index+"/SOURCE_CONSUMED.json"));dispositions.set(s.index,{index:s.index,module:s.module,source:s.source,status:"UNINVOKED",whole_adopted:false});}
  check("complete disjoint partition",dispositions.size===subjects.length);
  check("consumption record count",pins.filter(x=>/^originals\/source_\d+\/SOURCE_CONSUMED.json$/.test(x.path)).length===batch.results.length);
  return {schema:"p196.independent-native-batch-audit.v1",nativeRun,nativeJob,nativeHead,selected:subjects.length,consumed:batch.results.length,passes:passProviders.length,rejected:batch.results.length-passProviders.length,uninvoked:batch.uninvoked.length,ordered_audits:passProviders.reduce((n,p)=>n+byBlob.get(p.source.git_blob).audits.length,0),checks,bad,dispositions:[...dispositions.values()].sort((a,b)=>a.index-b.index),new_providers:bad.length?[]:passProviders,qualification:"Exact original receipts and raw source/stdout/stderr readback; object pins checked against committed evidence index and original receipt. No second compilation or accepted-source replay."};
}
