function verifyNative67(I,H) {
 const {manifest:m,batch:b,files:F,members,priorRegistry:oldR,priorConsumption:oldC,run,job,artifact}=I;
 const checks=[],findings=[],accepted=[],rejected=[],uninvoked=[],entered=[];
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);};
 const eq=H.equal,pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const get=p=>{if(!F[p])throw new Error("Missing retained file "+p);return F[p];};
 const json=p=>JSON.parse(get(p).content);
 const std=x=>["Init","Lean","Std"].some(z=>x===z||x.startsWith(z+"."));
 const asMap=new Map(oldR.map(r=>[r.module,r]));
 const allMembers=new Map(members.map(r=>[r.path,r]));
 const auth=json("AUTHORIZATION.json"),restore=json("RESTORE_RECEIPT.json"),rt=json("RUNTIME.json");
 ck("exact terminal original",run.id===52923686373&&run.run_number===67&&run.run_attempt===1&&run.head_sha==="e81724fcd92c1f968355b51adcea3347b2c46dec"&&run.status==="completed"&&run.conclusion==="failure");
 ck("exact terminal job",job.jobs.length===1&&job.jobs[0].id===163849616750&&job.jobs[0].run_id===run.id&&job.jobs[0].status==="completed");
 ck("original artifact bound",artifact.id===18312323817&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.size_in_bytes===5515322&&artifact.digest==="sha256:e77660bf8a872aceece2ae2ed74d8043f225aeae70aedd26255e895207632590");
 ck("authorization binds original",String(auth.run_id)===String(run.id)&&auth.head===run.head_sha&&auth.continuation_run_number===67&&auth.plan_parent==="5c0f2e9db0fae1c7c24eb506b053d8f209109dd7");
 ck("authorization binds manifest",auth.manifest_sha256===get("RESTORE_MANIFEST.json").pin.sha256&&eq(m,json("RESTORE_MANIFEST.json")));
 ck("exact selected identities",m.subjects.length===53&&b.selected_source_count===53&&eq(auth.targets,m.subjects.map(s=>s.source.git_blob)));
 ck("complete emission inventory",members.length===1184&&allMembers.size===1184&&Object.keys(F).length===153);
 ck("all retained files identity checked",Object.entries(F).every(([p,f])=>eq(f.pin,pin(allMembers.get(p)))));
 ck("original counts and no reentry",b.results.length===14&&b.uninvoked.length===39&&b.installed_new_suppliers.length===10&&b.accepted_provider_invocations===0&&b.automatic_reentry_allowed===false);
 ck("exact runtime",rt.version_from_original===m.runtime.version&&eq(rt.archive,m.runtime.archive)&&eq(rt.executable,m.runtime.executable)&&rt.version_probe_invocations===0);
 ck("exact limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("canonical provider baseline",oldR.length===1093&&asMap.size===1093&&m.providers.length===1093&&m.providers.every(r=>{const p=asMap.get(r.module);return p&&eq(r.source,p.source)&&eq(r.object,p.object)&&eq(r.imports,p.imports)&&r.destination===p.destination;}));
 ck("copy-only restore",restore.status==="EXACT_ACCEPTED_COPIES"&&restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0&&restore.objects.length===1093);
 ck("every restored object bound",restore.objects.every(r=>{const p=asMap.get(r.module);return p&&r.mode==="0444"&&eq(r.source,p.source)&&eq(r.object,p.object);}));
 ck("prior consumption exact and unique",oldC.count===786&&oldC.consumed_source_ids.length===786&&new Set(oldC.consumed_source_ids).size===786&&oldC.automatic_reentry_allowed===false);
 const available=new Set(oldR.map(r=>r.module));
 for(const s of m.subjects) {
  const i=s.index,prefix="source_"+i+"/",result=b.results.find(r=>r.module===s.module);
  ck("fresh selected source "+i,!oldC.consumed_source_ids.includes(s.source.git_blob));
  const missing=s.imports.filter(x=>!std(x)&&!available.has(x));
  if(!result) {
   const u=json(prefix+"UNINVOKED.json");
   ck("explicit untouched source "+i,u.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&u.original_invocations===0&&u.module===s.module&&eq(u.source,s.source)&&b.uninvoked.includes(s.source.git_blob)&&!allMembers.has(prefix+"SOURCE_CONSUMED.json")&&!allMembers.has(prefix+"RECEIPT.json"));
   ck("exact missing suppliers "+i,missing.length>0&&eq(u.missing_modules,missing)&&b.blocked.some(x=>eq(x,u)));
   uninvoked.push({index:i,module:s.module,source:s.source,receipt:get(prefix+"UNINVOKED.json").pin,missing_modules:missing});
   continue;
  }
  entered.push(s.source.git_blob);
  const r=json(prefix+"RECEIPT.json"),c=json(prefix+"SOURCE_CONSUMED.json");
  const src=get(prefix+"SOURCE.lean.txt"),out=get(prefix+"STDOUT.txt"),err=get(prefix+"STDERR.txt");
  ck("entered all dependencies available "+i,missing.length===0);
  ck("source and batch receipt "+i,eq(src.pin,s.source)&&eq(r,result)&&eq(r.source,s.source)&&r.module===s.module);
  ck("actual one source entry "+i,r.original_invocations===1&&r.accepted_provider_invocations===0&&c.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&c.reentry_allowed===false&&eq(c.target,s)&&eq(r.limits,m.limits)&&eq(c.limits,m.limits));
  ck("exact compiler command "+i,c.command.length===6&&c.command[0]==="/home/runner/work/_temp/native311-runtime-52923686373/lean-4.19.0-linux/bin/lean"&&c.command[1]==="-j"&&c.command[2]==="1"&&c.command[3]==="-o"&&c.command[4]==="/home/runner/work/_temp/p196-native311-originals/"+prefix+s.module.split(".").at(-1)+".olean"&&c.command[5]===s.relative_source);
  ck("stream identities "+i,r.stdout.bytes===out.pin.bytes&&r.stdout.sha256===out.pin.sha256&&r.stderr.bytes===err.pin.bytes&&r.stderr.sha256===err.pin.sha256);
  const imports=[...src.content.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const literals=src.content.split("\n").filter(x=>x.trim().startsWith("#print axioms")).map(x=>x.trim());
  const options=[...src.content.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
  ck("unchanged imports options audits "+i,eq(imports,s.imports)&&eq(options,s.options)&&eq(literals,s.literal_ordered_audits));
  ck("no unproved proof escape "+i,!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(src.content)&&!/\b(debug\.skipKernelTC|implemented_by)\b/.test(src.content));
  if(r.status!=="PASS"){
   ck("reject has no admitted object "+i,r.status==="REJECTED"&&r.exit_code!==0&&r.adoptable_object===false&&!r.candidate_object&&!allMembers.has(prefix+"INSTALLED_SUPPLIER.json"));
   rejected.push({index:i,module:s.module,source:s.source,receipt:get(prefix+"RECEIPT.json").pin,stdout:out.pin,stderr:err.pin});
   continue;
  }
  const ax=/'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])/g;
  const reports=[...out.content.matchAll(ax)].map(x=>({declaration:x[1],axioms:x[2]?x[2].split(",").map(a=>a.trim()).filter(Boolean):[]}));
  ck("native success clean output "+i,r.exit_code===0&&r.adoptable_object===true&&err.content===""&&out.content.replace(ax,"").trim()==="");
  ck("all exact ordered audits "+i,eq(reports,r.printed_axioms)&&eq(reports.map(a=>a.declaration),s.audits));
  ck("only justified Lean axioms "+i,reports.every(a=>a.axioms.every(z=>["propext","Classical.choice","Quot.sound"].includes(z))));
  const objpath=prefix+s.module.split(".").at(-1)+".olean",obj=get(objpath),installed=json(prefix+"INSTALLED_SUPPLIER.json");
  ck("exact candidate object bytes "+i,eq(obj.pin,r.candidate_object)&&obj.encoding==="base64"&&eq(installed.object,obj.pin));
  ck("same installed supplier "+i,installed.module===s.module&&installed.mode==="0444"&&eq(installed.source,s.source)&&eq(installed.audits,reports)&&installed.accepted_provider_invocations===0&&b.installed_new_suppliers.some(z=>eq(z,installed)));
  accepted.push({index:i,module:s.module,source:s.source,imports:s.imports,receipt:get(prefix+"RECEIPT.json").pin,stdout:out.pin,stderr:err.pin,consumed:get(prefix+"SOURCE_CONSUMED.json").pin,installed:get(prefix+"INSTALLED_SUPPLIER.json").pin,object:obj.pin,object_member:objpath,printed_axioms:reports,source_review_authority:s.source_review_authority??null});
  available.add(s.module);
 }
 ck("exact outcome indices",eq(accepted.map(x=>x.index),[0,1,2,3,4,5,6,7,8,19])&&eq(rejected.map(x=>x.index),[9,20,32,46])&&uninvoked.length===39);
 ck("exact 35 passed audits",accepted.reduce((n,x)=>n+x.printed_axioms.length,0)===35);
 ck("unique14 new source consumptions",entered.length===14&&new Set(entered).size===14&&entered.every(x=>!oldC.consumed_source_ids.includes(x)));
 return {schema:"P196_ROOT_NATIVE67_EXACT_ORIGINAL_CUSTODY_REVIEW_V1",status:findings.length?"FINDINGS":"CLOSED",check_count:checks.length,checks,findings,accepted,rejected,uninvoked,entered_source_ids:entered,counts:{selected:53,invoked:14,pass:10,rejected:4,uninvoked:39,passed_audits:35,accepted_provider_invocations:0},scope:{global_P196:"OPEN",finite_candidate:"W20/T240 only; no global lifting or necessary-candidate bridge is established",independent_official_lean4checker:"NOT_RUN; no claim",verification:"Actual original Lean4.19 compiler success with exact ordered axiom audit; no recompile in this review"}};
}