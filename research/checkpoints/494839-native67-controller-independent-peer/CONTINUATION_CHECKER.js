function checkNative67Data(input){
 const checks=[],failures=[];
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 function eq(label,a,b){const pass=canonical(a)===canonical(b);checks.push({label,pass});if(!pass)failures.push({label,actual:a,expected:b});}
 const truth=(label,b)=>eq(label,!!b,true);
 const read=p=>{const got=input.evidence[p.git_blob];if(!got)throw Error("Missing immutable input "+p.git_blob);eq("input pin "+p.git_blob,got.pin,p);return got.raw;};
 const doc=p=>JSON.parse(read(p));
 const {m,selection:s,prior,authorization:a,batch,dispositions:ds,ledger,oldLedger,registry,adoption,rows,constants:c}=input;

 eq("selection schema",s.schema,"P196_NATIVE67_EXACT_MEASURED_SOURCE_SELECTION_V1");
 eq("selection author-only status",s.status,"AUTHOR_COMPLETE_PENDING_ROOT_SOURCE_APPROVAL");eq("selection not activated",s.execution_authorized,false);
 eq("selection subjects",s.subjects,m.subjects);eq("selection counts",s.counts,c.NATIVE67_COUNTS);
 for(const [key,constant] of Object.entries({canonical_registry:"NATIVE67_REGISTRY_PIN",canonical_consumption:"NATIVE67_CUMULATIVE_PIN",original66_adoption:"NATIVE67_ORIGINAL66_ADOPTION_PIN",original66_manifest:"NATIVE67_ORIGINAL66_MANIFEST_PIN",original66_batch:"NATIVE67_ORIGINAL66_BATCH_PIN",original66_dispositions:"NATIVE67_ORIGINAL66_DISPOSITIONS_PIN"}))eq("selection "+key,s[key],c[constant]);
 eq("manifest schema",m.schema,"P196_NATIVE67_FROZEN_MEASURED_CONTINUATION_MANIFEST_V1");eq("manifest status",m.status,"FROZEN_SOURCE_ONLY_AWAITING_ROOT_ACTIVATION");
 eq("manifest repository",m.repository,"taco-jpg/p196-algorithm");eq("manifest branch",m.branch,"main");
 for(const [key,value] of Object.entries({owner:"/root",head:c.NATIVE67_ORIGINAL66_HEAD,plan_parent:c.NATIVE67_ORIGINAL66_STAGE,run_id:"52913307629",continuation_run_number:66,manifest_sha256:c.NATIVE67_ORIGINAL66_MANIFEST_PIN.sha256,targets:prior.subjects.map(r=>r.source.git_blob),accepted_registry:c.NATIVE65_REGISTRY_PIN,cumulative_consumption:c.NATIVE65_CUMULATIVE_PIN,accepted_provider_invocations:0,automatic_reentry_allowed:false}))eq("original authorization "+key,a[key],value);
 for(const key of ["runtime","partial_artifact","stdlib_provider","limits","native_owner","activation_owner","retained_foundation","legacy_checkout_archive"])eq("retained "+key,m[key],prior[key]);
 eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 eq("prior subject count",prior.subjects.length,62);eq("batch selected",batch.selected_source_count,62);eq("original entered count",batch.results.length,13);eq("original blocked count",batch.blocked.length,49);
 eq("batch no provider entry",batch.accepted_provider_invocations,0);eq("batch no autoreentry",batch.automatic_reentry_allowed,false);
 const entered=new Map(batch.results.map(r=>[r.source.git_blob,r])),blocked=new Map(batch.blocked.map(r=>[r.source.git_blob,r]));
 eq("unique original entered",entered.size,13);eq("unique original blocked",blocked.size,49);
 truth("entered blocked disjoint",[...entered.keys()].every(k=>!blocked.has(k)));
 eq("original entry coverage",[...entered.keys(),...blocked.keys()].sort(),prior.subjects.map(r=>r.source.git_blob).sort());
 eq("uninvoked order",batch.uninvoked,batch.blocked.map(r=>r.source.git_blob));eq("disposition count",ds.length,62);
 eq("adoption schema",adoption.schema,"P196_ROOT_ORIGINAL66_CANONICAL_ADOPTION_V1");eq("adoption status",adoption.status,"CLOSED_NATIVE_VERIFIED_ORIGINAL_RESULTS_ADOPTED");
 eq("adoption member manifest role",adoption.original_manifest,c.NATIVE67_ORIGINAL66_MEMBER_MANIFEST_PIN);
 truth("archive and executed manifests distinct",adoption.original_manifest.git_blob!==c.NATIVE67_ORIGINAL66_MANIFEST_PIN.git_blob);
 for(const [key,constant] of Object.entries({original_batch:"NATIVE67_ORIGINAL66_BATCH_PIN",canonical_registry:"NATIVE67_REGISTRY_PIN",canonical_consumption:"NATIVE67_CUMULATIVE_PIN",new_registry_rows:"NATIVE67_ORIGINAL66_PROVIDER_ROWS_PIN",qualified_warning:"NATIVE67_ORIGINAL66_WARNING20_PIN"}))eq("adoption "+key,adoption[key],c[constant]);
 eq("adoption counts",adoption.counts,{selected:62,invoked:13,pass:9,rejected:4,uninvoked:49,native_audits:106,registry:1093,consumption:786});eq("rejected indices",adoption.rejected_indices,[1,24,38,55]);

 const knownOld=new Set(prior.providers.map(r=>r.module).concat(["Std","Lean"]));
 for(let i=0;i<prior.subjects.length;i++){
  const old=prior.subjects[i],d=ds[i],id=old.source.git_blob,missing=old.imports.filter(x=>!knownOld.has(x));
  eq("disposition index "+i,d.index,i);eq("disposition module "+i,d.module,old.module);eq("disposition source "+i,d.source,old.source);
  if(entered.has(id)){
   const row=entered.get(id),r=doc(d.receipt),marker=doc(d.consumed);
   eq("original available "+i,missing,[]);eq("original module "+i,row.module,old.module);eq("original source "+i,row.source,old.source);eq("single original entry "+i,row.original_invocations,1);eq("original provider zero "+i,row.accepted_provider_invocations,0);eq("original limits "+i,row.limits,m.limits);
   eq("disposition status "+i,row.status,d.status);eq("disposition entry "+i,d.original_invocations,1);eq("receipt whole "+i,r,row);
   for(const stream of ["stdout","stderr"])eq("stream tuple "+i+" "+stream,{bytes:d[stream].bytes,sha256:d[stream].sha256},row[stream]);
   for(const [key,value] of Object.entries({status:"CONSUMED_BEFORE_PROCESS_ENTRY",target:old,limits:m.limits,reentry_allowed:false,unknown_outcome_requires_preservation:true}))eq("consumption "+i+" "+key,marker[key],value);
   eq("command target "+i,marker.command.at(-1),old.relative_source);
   if(row.status==="PASS"){eq("PASS exit "+i,row.exit_code,0);eq("PASS adoptable "+i,row.adoptable_object,true);knownOld.add(old.module);}else{eq("failure status "+i,row.status,"REJECTED");eq("failure exit "+i,row.exit_code,1);eq("failure not adoptable "+i,row.adoptable_object,false);}
  }else{
   truth("uninvoked missing supplier "+i,missing.length>0);eq("uninvoked exact dependency record "+i,blocked.get(id),{status:"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",module:old.module,source:old.source,missing_modules:missing,original_invocations:0});eq("uninvoked disposition "+i,d.status,"EXPLICIT_UNINVOKED");eq("uninvoked zero entries "+i,d.original_invocations,0);eq("uninvoked whole file "+i,doc(d.uninvoked),blocked.get(id));
  }
 }
 eq("old ledger count",oldLedger.consumed_source_ids.length,773);eq("old ledger unique",new Set(oldLedger.consumed_source_ids).size,773);
 eq("all consumed order retained",ledger.consumed_source_ids,oldLedger.consumed_source_ids.concat(batch.results.map(r=>r.source.git_blob)));eq("current ledger count",ledger.count,786);eq("current ledger unique",new Set(ledger.consumed_source_ids).size,786);
 eq("ledger status",ledger.status,"CANONICAL_ORIGINAL66_CONSUMPTION_ADOPTED");eq("ledger prior basis",ledger.basis.prior,c.NATIVE65_CUMULATIVE_PIN);eq("ledger current batch",ledger.basis.original66_batch,c.NATIVE67_ORIGINAL66_BATCH_PIN);eq("ledger no reentry",ledger.automatic_reentry_allowed,false);
 eq("manifest full provider rows",m.providers,registry);eq("old provider prefix",registry.slice(0,1084),prior.providers);eq("new provider suffix",registry.slice(1084),rows);eq("new provider count",rows.length,9);eq("registry count",registry.length,1093);eq("registry unique modules",new Set(registry.map(r=>r.module)).size,1093);eq("manifest provider count",m.provider_count,1093);eq("provider raw bytes",m.provider_raw_bytes,registry.reduce((a,r)=>a+r.object.bytes,0));
 const accepted=new Map(adoption.accepted_results.map(r=>[r.source.git_blob,r]));eq("adopted exact PASS set",[...accepted.keys()].sort(),batch.results.filter(r=>r.status==="PASS").map(r=>r.source.git_blob).sort());eq("adopted result unique",accepted.size,9);
 let totalAudits=0;
 for(const row of rows){
  const id=row.source.git_blob,old=prior.subjects.find(r=>r.source.git_blob===id),original=entered.get(id),approved=accepted.get(id),p=row.provider,receipt=doc(p.receipt),tag=old.index;
  eq("adopted receipt "+tag,receipt,original);eq("adopted source "+tag,row.source,original.source);eq("adopted module "+tag,row.module,original.module);eq("adopted imports "+tag,row.imports,old.imports);eq("adopted object "+tag,row.object,original.candidate_object);
  eq("adopted zero exit "+tag,original.exit_code,0);eq("adopted empty stderr "+tag,original.stderr.bytes,0);
  for(const [key,value] of Object.entries({source:row.source,object:row.object,native_receipt:p.receipt,member:p.member,audited_declarations:old.audits}))eq("approval "+tag+" "+key,approved[key],value);
  const stdout=read(approved.stdout),printed=[...stdout.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(z=>({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(x=>x.trim()).filter(Boolean)}));
  eq("strict original printed names "+tag,printed.map(r=>r.declaration),old.audits);eq("strict original printed rows "+tag,printed,receipt.printed_axioms);
  truth("only permitted axioms "+tag,printed.every(r=>r.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));truth("no sorry axiom "+tag,!stdout.includes("sorryAx"));
  totalAudits+=printed.length;
  eq("native receipt mode "+tag,p.receipt_mode??"native","native");eq("native adopted receipt source "+tag,receipt.source.git_blob,row.source.git_blob);eq("native adopted object tuple "+tag,receipt.candidate_object,row.object);eq("native receipt status "+tag,receipt.status,"PASS");eq("native receipt adoptable "+tag,receipt.adoptable_object,true);
 }
 eq("total adopted audits",totalAudits,106);

 const ids=m.subjects.map(r=>r.source.git_blob),consumed=new Set(ledger.consumed_source_ids),acceptedIDs=new Set(registry.map(r=>r.source.git_blob));
 eq("current exact targets",ids,c.NATIVE67_TARGETS);eq("current unique targets",new Set(ids).size,53);truth("no consumed target",ids.every(id=>!consumed.has(id)));truth("no accepted target",ids.every(id=>!acceptedIDs.has(id)));
 const sourceImports=text=>text.split(/\r?\n/).filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 const contract=text=>{const rx=/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|elab|instance)\s+(?:"([^"]+)"|([A-Za-z0-9_'.]+))/gm,ms=[...text.matchAll(rx)];return{declarations:ms.map((q,i)=>{let body=text.slice(q.index,ms[i+1]?.index??text.length);const au=body.indexOf("\n#print axioms");if(au>=0)body=body.slice(0,au);body=body.trimEnd();const proof=body.indexOf(" := by"),value=body.indexOf(" := ");return{name:q[2]??q[3],kind:q[1],header:proof>=0?body.slice(0,proof):value>=0?body.slice(0,value):body};}),imports:sourceImports(text),options:text.split(/\r?\n/).filter(l=>l.startsWith("set_option ")),audits:text.split(/\r?\n/).filter(l=>l.startsWith("#print axioms "))};};
 const known=new Set(registry.map(r=>r.module).concat(["Std","Lean"])),positions=[],repairs=[],unchanged=[];
 for(let i=0;i<m.subjects.length;i++){
  const target=m.subjects[i],pos=target.original66_index,old=prior.subjects[pos],review=target.source_review_authority,id=old.source.git_blob;
  positions.push(pos);eq("current index "+i,target.index,i);eq("current original source "+i,target.original66_source,old.source);
  for(const k of ["module","relative_source","imports","options","audits","literal_ordered_audits"])eq("contract metadata "+i+" "+k,target[k],old[k]);
  eq("review current source "+i,review.source,target.source);eq("review canonical adoption "+i,review.canonical_adoption,c.NATIVE67_ORIGINAL66_ADOPTION_PIN);
  if(target.status==="ORIGINAL66_EXPLICIT_UNINVOKED"){
   unchanged.push(i);eq("unchanged partition "+i,target.partition,"unchanged_original66_uninvoked");eq("unchanged full source "+i,target.source,old.source);truth("unchanged was blocked "+i,blocked.has(id));eq("unchanged original manifest "+i,review.original66_manifest,c.NATIVE67_ORIGINAL66_MANIFEST_PIN);eq("unchanged original position "+i,review.original66_index,pos);eq("unchanged receipt body "+i,doc(review.uninvoked_record),blocked.get(id));
  }else{
   repairs.push(i);const failed=entered.get(id),d=ds[pos];eq("fresh repair status "+i,target.status,"FRESH_MEASURED_ORIGINAL66_REPAIR_UNINVOKED");eq("fresh repair partition "+i,target.partition,"measured_original66_repair");eq("repair predecessor rejected "+i,failed.status,"REJECTED");eq("repair predecessor exit "+i,failed.exit_code,1);truth("repair fresh source "+i,target.source.git_blob!==id);eq("repair review old source "+i,review.original_source,old.source);
   for(const [key,value] of Object.entries({original66_receipt:d.receipt,original66_consumed:d.consumed,original66_stdout:d.stdout}))eq("repair exact measured evidence "+i+" "+key,review[key],value);
   const before=contract(read(old.source)),after=contract(read(target.source));eq("whole source contract "+i,after,before);
   before.declarations.forEach((v,j)=>eq("retained declaration "+i+"."+j,after.declarations[j],v));
   for(const k of ["author_index","api","whole_inverse","independent_peer"])truth("repair authority pin "+i+" "+k,typeof review[k]?.git_blob==="string"&&review[k].git_blob.length===40);
  }
  const raw=read(target.source);eq("literal imports "+i,sourceImports(raw),target.imports);eq("module path "+i,target.relative_source,target.module.replaceAll(".","/")+".lean");
  truth("new module "+i,!known.has(target.module));truth("topological exact imports "+i,target.imports.every(x=>known.has(x)));
  eq("literal audit lines "+i,raw.split(/\r?\n/).map(x=>x.trim()).filter(x=>x.startsWith("#print axioms ")),target.literal_ordered_audits);eq("literal options "+i,raw.split(/\r?\n/).filter(x=>x.startsWith("set_option ")),target.options);eq("audit count "+i,target.audits.length,target.literal_ordered_audits.length);known.add(target.module);
 }
 eq("all nonPASS original positions",positions,prior.subjects.map((r,i)=>accepted.has(r.source.git_blob)?null:i).filter(i=>i!==null));eq("repair count",repairs.length,4);eq("unchanged count",unchanged.length,49);eq("repair partition map",s.partitions.measured_repairs,repairs);eq("unchanged partition map",s.partitions.unchanged_uninvoked,unchanged);
 eq("current audit total",m.subjects.reduce((a,r)=>a+r.audits.length,0),319);eq("current source byte total",m.subjects.reduce((a,r)=>a+r.source.bytes,0),987971);
 return {schema:"P196_NATIVE67_INDEPENDENT_STATIC_DATA_COMPARISONS_V1",checks,count:checks.length,failures,findings:failures.length,scope:"Immutable source text, exact receipts and metadata only; no controller, guard, source, provider, artifact endpoint or Lean execution."};
}