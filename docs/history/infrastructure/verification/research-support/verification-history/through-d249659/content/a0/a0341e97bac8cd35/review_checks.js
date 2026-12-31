return function review(input,p,H){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sig=x=>[x.bytes,x.sha256,x.git_blob||x.git_blob_sha1].join(":");
 const table=s=>{const start=s.indexOf("BINDINGS = ")+11,end=s.indexOf("\n}\n",start)+2;return {start,end,text:s.slice(start,end),value:JSON.parse(s.slice(start,end))};};
 const a=table(p.original_module.content),b=table(p.selected_module.content);
 check("original reviewed source",sig(H.pin(p.original_module.content))===sig(p.original_module.pin)&&p.original_module.pin.git_blob===input.original_source);
 check("selected full source",sig(H.pin(p.selected_module.content))===sig(input.selected_source));
 check("selected full tests",sig(H.pin(p.selected_tests.content))===sig(input.selected_tests));
 check("unchanged original9 bindings",Object.keys(a.value).length===9&&Object.entries(a.value).every(([k,v])=>same(v,b.value[k])));
 check("exact14 added bindings",Object.keys(p.added_bindings).length===14&&Object.keys(b.value).length===23&&same(b.value,p.bindings));
 let s=p.original_module.content.slice(0,a.start)+JSON.stringify(p.bindings,null,2)+p.original_module.content.slice(a.end);
 for(const [old,fresh]of p.module_delta.literal_replacements){check("unique source delta "+old.slice(0,30),s.split(old).length===2);s=s.replace(old,fresh);}
 check("exact forward source",s===p.selected_module.content);
 let r=p.selected_module.content;for(const [old,fresh]of [...p.module_delta.literal_replacements].reverse())r=r.replace(fresh,old);
 const rt=table(r);r=r.slice(0,rt.start)+a.text+r.slice(rt.end);check("exact inverse source",r===p.original_module.content);
 let t=p.original_tests.content;for(const [old,fresh]of p.tests_delta){check("unique test delta "+old.slice(0,30),t.split(old).length===2);t=t.replace(old,fresh);}check("exact forward tests",t===p.selected_tests.content);
 let tr=p.selected_tests.content;for(const [old,fresh]of [...p.tests_delta].reverse())tr=tr.replace(fresh,old);check("exact inverse33 original tests",tr===p.original_tests.content&&(tr.match(/^    def test_/gm)||[]).length===33);
 check("41 tests and mandatory actual cases",(p.selected_tests.content.match(/^    def test_/gm)||[]).length===41&&p.selected_tests.content.includes("for name, binding in inspector.BINDINGS.items():")&&!/skipTest\(|@unittest\.skip/.test(p.selected_tests.content));
 const dirs=new Map(input.directories.flatMap(d=>d.data.map(f=>[f.path,f]))),files=new Map();
 for(const f of p.files){const pin=H.pin(f.content),e=dirs.get(f.path);files.set(f.path,f);check(f.path+" raw hash",sig(pin)===sig(f.pin));check(f.path+" independent immutable path",f.ref===input.observed_commit&&e?.type==="file"&&e.sha===pin.git_blob&&e.size===pin.bytes);}
 function sorted(v){if(Array.isArray(v))return v.map(sorted);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])]));return v;}
 const pairs=new Set(["ROOT_ACTUAL_FAILURE.json|SOURCE_FAILURE.log","FAILURE.json|SOURCE_COMPILE.log","ROOT_FAILURE.json|FAILED_SOURCE.log"]);let admits=0,failures=0;
 for(const [path,binding]of Object.entries(p.added_bindings)){
  const prefix=path.slice(0,path.lastIndexOf("/")+1),f=files.get(path),v=JSON.parse(f.content),rf=files.get(prefix+"LEAN_VERIFICATION.redacted.json"),r=JSON.parse(rf.content),item=r.modules[0],stages=r.stages.slice(2),admitted=binding.kind==="admitted";
  check(path+" raw/wire",sig(f.pin)===sig(binding.manifest)&&H.sha256(H.utf8(JSON.stringify(sorted(v))))===binding.canonical_wire_sha256);
  check(path+" receipt",sig(rf.pin)===sig(binding.receipt));
  check(path+" target/disposition",same(v.target_order,[binding.module])&&same(r.target_order,[binding.module])&&same(v.admitted_modules,admitted?[binding.module]:[])&&same(r.accepted_modules,v.admitted_modules)&&item.accepted===admitted&&item.status===binding.item_status&&r.schema===binding.receipt_schema&&r.status===binding.receipt_status);
  check(path+" run/head",String(binding.original_run_id)===r.github.GITHUB_RUN_ID&&binding.original_head===r.github.GITHUB_SHA&&r.github.GITHUB_RUN_ATTEMPT==="1");
  check(path+" zero provider execution",["accepted_source_recompilations_started","accepted_provider_replays_started","accepted_provider_stage_reruns_started","provider_reconstruction_attempts"].every(k=>r[k]===0)&&r.provider_verification_is_repeated===false);
  for(const [name,pin]of Object.entries({...binding.custody,...binding.auxiliary})){const f=files.get(prefix+name);check(path+" custody "+name,!!f&&sig(f.pin)===sig(pin));}
  if(admitted){admits++;check(path+" original3 gates",same(stages.map(s=>s.kind),["compile","default_replay","full_literal_audit"])&&stages.every(s=>s.returncode===0&&s.protected_unchanged===true)&&item.compiled_object!==undefined);}
  else{failures++;const rn=binding.failure_record_name||"ROOT_ACTUAL_FAILURE.json",ln=binding.failure_log_name||"SOURCE_FAILURE.log",record=JSON.parse(files.get(prefix+rn).content);check(path+" exact failed layout",pairs.has(rn+"|"+ln)&&same(Object.keys(binding.custody),[rn])&&same(Object.keys(binding.auxiliary),[ln]));check(path+" remains failed",record.status==="REJECTED_NO_ADMISSION"&&record.conjecture_status==="UNRESOLVED"&&stages.length===1&&stages[0].kind==="compile"&&stages[0].returncode!==0&&!Object.hasOwn(item,"compiled_object"));}
 }
 check("10 added admissions/4 preserved failures",admits===10&&failures===4);
 return {schema:"p196-public23-root-independent-review-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,independent_directories:input.directories.length,whole_raw_bodies:p.files.length,added_original_admissions:admits,added_original_failures:failures,python:"NOT_RUN",actual_objects_decoded:0,native:"NOT_RUN"};
}
