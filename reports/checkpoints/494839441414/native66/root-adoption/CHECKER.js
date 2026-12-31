function verifyAdoption66(I,H){
 const checks=[],findings=[];const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);};
 const {q,b,m,s,oldR,R,N,oldC,C,E,S,w,sources}=I;
 const pin=x=>x?({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}):null,mem=new Map(m.members.map(x=>[x.name,x]));
 ck("exact original",m.original_run===52913307629&&m.original_job===163815700704&&m.original_head==="f5f192e5493a4e0039751fa65706f2d4915f6272"&&m.artifact_id===18308803861);
 ck("recovery no compiler or provider",m.compiler_calls===0&&m.provider_calls===0);
 ck("proposal zero findings",q.failures.length===0);
 ck("selection62",s.subjects.length===62&&q.dispositions.length===62&&b.selected_source_count===62);
 ck("batch13/9/49 no replay",b.results.length===13&&b.uninvoked.length===49&&b.installed_new_suppliers.length===9&&b.accepted_provider_invocations===0&&b.automatic_reentry_allowed===false);
 ck("31 texts",S.length===31&&Object.keys(E).length===31);
 for(const p of S)ck("text "+p.git_blob,H.equal(H.textPin(E[p.git_blob]),p));
 const invoked=[],pass=[],reject=[];let auditCount=0;
 for(let i=0;i<62;i++){
  const sub=s.subjects[i],d=q.dispositions[i],result=b.results.find(x=>x.source.git_blob===sub.source.git_blob);
  ck("identity "+i,d.index===i&&d.module===sub.module&&H.equal(d.source,sub.source));
  ck("source "+i,H.equal(H.textPin(sources[sub.source.git_blob]),sub.source));
  if(d.original_invocations===1){
   invoked.push(sub.source.git_blob);const marker=JSON.parse(E[d.consumed.git_blob]);
   ck("marker member "+i,H.equal(pin(mem.get("source_"+i+"/SOURCE_CONSUMED.json")),d.consumed));
   ck("marker target "+i,H.equal(marker.target,sub)&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false);
   ck("command "+i,marker.command[0].includes("52913307629")&&marker.command.includes("-o")&&marker.command.at(-1)===sub.relative_source);
   ck("result "+i,result&&result.original_invocations===1&&result.accepted_provider_invocations===0&&result.status===d.status&&H.equal(result.source,sub.source));
   ck("receipt member "+i,H.equal(pin(mem.get("source_"+i+"/RECEIPT.json")),d.receipt));
   (d.status==="PASS"?pass:reject).push(i);
  } else ck("explicit uninvoked "+i,d.original_invocations===0&&d.status==="EXPLICIT_UNINVOKED"&&b.uninvoked.includes(sub.source.git_blob)&&!result&&!mem.has("source_"+i+"/SOURCE_CONSUMED.json"));
 }
 ck("exact nine passes four rejects",H.equal(pass,[0,20,21,22,23,35,40,42,44])&&H.equal(reject,[1,24,38,55]));
 for(const a of q.adoptions){
  const i=a.index,sub=s.subjects[i],r=JSON.parse(E[a.receipt.git_blob]),stdout=E[a.stdout.git_blob];
  const re=/'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])/g;
  const reports=[...stdout.matchAll(re)].map(x=>({declaration:x[1],axioms:x[2]?x[2].split(",").map(v=>v.trim()).filter(Boolean):[]}));
  ck("receipt equals batch "+i,H.equal(r,b.results.find(x=>x.module===a.module)));
  ck("native pass "+i,r.status==="PASS"&&r.exit_code===0&&r.original_invocations===1&&r.accepted_provider_invocations===0&&r.adoptable_object===true);
  ck("stderr empty "+i,r.stderr.bytes===0&&r.stderr.sha256===H.textPin("").sha256);
  ck("stdout identity "+i,r.stdout.bytes===a.stdout.bytes&&r.stdout.sha256===a.stdout.sha256);
  ck("ordered audits "+i,H.equal(reports,r.printed_axioms)&&H.equal(reports,a.printed_axioms)&&H.equal(reports.map(x=>x.declaration),sub.audits));
  ck("axioms "+i,reports.every(x=>x.axioms.every(ax=>["propext","Classical.choice","Quot.sound"].includes(ax))));
  ck("only approved residual "+i,stdout.replace(re,"").trim()===(i===20?w.warning_exact.trim():""));
  if(i===20)ck("exact warning review",H.equal(a.source,w.source)&&H.equal(a.receipt,w.receipt)&&H.equal(a.object,w.candidate_object)&&H.equal(reports,w.ordered_audits));
  const p=a.proposed_provider,pr=p.provider;
  ck("object exact "+i,H.equal(pin(mem.get(a.member)),a.object)&&H.equal(a.object,r.candidate_object)&&H.equal(p.object,a.object));
  ck("provider source "+i,p.module===sub.module&&H.equal(p.source,sub.source)&&H.equal(p.imports,sub.imports)&&p.destination===sub.module.replaceAll(".","/")+".olean");
  ck("artifact carrier "+i,pr.kind==="original_artifact_zip_member"&&pr.artifact_id===18308803861&&pr.archive_git_blob_published===false&&H.equal(pr.archive,m.archive)&&pr.member===a.member&&H.equal(pr.receipt,a.receipt)&&pr.receipt_mode==="native"&&pr.adoptable_object_required===true&&pr.original_run===m.original_run&&pr.original_job===m.original_job&&pr.original_head===m.original_head);
  ck("exact new row "+i,H.equal(N.find(x=>x.module===a.module),p));
  auditCount+=reports.length;
 }
 ck("106 audits",auditCount===106);
 ck("append registry",oldR.length===1084&&N.length===9&&R.length===1093&&H.equal(R.slice(0,1084),oldR)&&H.equal(R.slice(1084),N));
 ck("unique modules",new Set(R.map(x=>x.module)).size===R.length);
 const accepted=new Set(R.map(x=>x.module));
 for(const n of N)ck("imports "+n.module,n.imports.every(x=>x==="Lean"||x==="Init"||x.startsWith("Lean.")||x.startsWith("Init.")||accepted.has(x)));
 ck("append consumption",oldC.consumed_source_ids.length===773&&C.count===786&&C.consumed_source_ids.length===786&&H.equal(C.consumed_source_ids.slice(0,773),oldC.consumed_source_ids)&&H.equal(C.consumed_source_ids.slice(773),invoked));
 ck("unique consumption no reentry",new Set(C.consumed_source_ids).size===786&&C.automatic_reentry_allowed===false);
 ck("49 untouched",b.uninvoked.every(x=>!C.consumed_source_ids.includes(x)));
 return {schema:"P196_ROOT_NATIVE66_INDEPENDENT_ADOPTION_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED",check_count:checks.length,findings,checks,counts:{selected:62,invoked:13,pass:9,rejected:4,uninvoked:49,native_audits:auditCount,registry:1093,consumption:786},pass_indices:pass,rejected_indices:reject};
}
