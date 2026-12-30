function verify55(H,load){
const checks=[],check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
const eq=(a,b)=>canonical(a)===canonical(b);
const pin=s=>({git_blob:H.gitBlobBytes(H.utf8Bytes(s)),bytes:H.byteLength(s),sha256:H.sha256Text(s)});
const m=load("native55_frozen_manifest"),b=load("native55_original_batch"),e=load("native55_source_evidence"),idx=load("native55_file_index"),pub=load("native55_publication_manifest"),ad=load("native55_proposed_adoption"),rec=load("native55_proposed_record"),reg=load("registry959"),old=load("registry941"),led=load("consumption582"),ol=load("consumption556"),rest=load("native55_restored_providers");
const files=new Map(idx.files.map(x=>[x.path,x])),published=new Map(pub.published_files.map(x=>[x.path,x])),raws=new Map(e.records.map(x=>[x.path,x])),result=new Map(b.results.map(x=>[x.source.git_blob,x]));
const samePin=(a,p)=>a&&p&&a.git_blob===p.git_blob&&a.bytes===p.bytes&&a.sha256===p.sha256;
check("original72subjects",m.subjects.length===72);
check("original26receipts",b.results.length===26);
check("original46explicituninvoked",b.uninvoked.length===46&&b.blocked.length===46);
check("automaticreentryfalse",b.automatic_reentry_allowed===false&&b.accepted_provider_invocations===0);
check("registry959",reg.length===959&&old.length===941);
old.forEach((p,i)=>check("unchanged941provider:"+i,eq(p,reg[i])));
check("ledger582",led.consumed_source_ids.length===582&&ol.consumed_source_ids.length===556);
check("ledgeroldprefix",eq(led.consumed_source_ids.slice(0,556),ol.consumed_source_ids));
check("ledgerpreviousruns",eq(led.runs.slice(0,ol.runs.length),ol.runs));
check("ledgernoduplicates",new Set(led.consumed_source_ids).size===582);
check("restorenoexecution",rest.accepted_compiler_invocations===0&&rest.accepted_kernel_replays===0);
check("restored941",rest.objects.length===941);
rest.objects.forEach((p,i)=>check("restored941exact:"+i,p.mode==="0444"&&p.module===old[i].module&&eq(p.source,old[i].source)&&eq(p.object,old[i].object)&&p.provider===old[i].provider.kind));
for(const rr of e.records){const p=pin(rr.raw_utf8);check("raw3identity:"+rr.path,samePin(p,rr.pin));check("indexidentity:"+rr.path,samePin(rr.pin,files.get(rr.path)));check("publicationidentity:"+rr.path,samePin(rr.pin,published.get(rr.path)));}
const consumed=[],pass=[],rejected=[],uninvoked=[];let auditCount=0,newBytes=0;
for(let i=0;i<m.subjects.length;i++){
 const s=m.subjects[i],base="originals/source_"+i+"/",d=rec.dispositions[i],r=result.get(s.source.git_blob);
 check("dispositionidentity:"+i,d.index===i&&d.module===s.module&&samePin(d.source,s.source));
 if(!r){const urec=raws.get(base+"UNINVOKED.json");check("explicituninvokedrecord:"+i,!!urec);if(!urec)continue;const u=JSON.parse(urec.raw_utf8);
 check("uninvokedexact:"+i,u.original_invocations===0&&samePin(u.source,s.source)&&u.module===s.module&&u.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER");
 check("uninvokedbatch:"+i,eq(u,b.blocked.find(x=>x.source.git_blob===s.source.git_blob)));
 check("uninvokednotconsumed:"+i,!led.consumed_source_ids.includes(s.source.git_blob)&&!raws.has(base+"SOURCE_CONSUMED.json")&&!raws.has(base+"RECEIPT.json"));
 check("uninvokedreason:"+i,u.missing_modules.length>0&&u.missing_modules.every(n=>s.imports.includes(n)));
 uninvoked.push(s.source.git_blob);continue;}
 consumed.push(s.source.git_blob);
 const receiptRec=raws.get(base+"RECEIPT.json"),markerRec=raws.get(base+"SOURCE_CONSUMED.json"),sourceRec=raws.get(base+"SOURCE.lean.txt"),stdoutRec=raws.get(base+"STDOUT.txt"),stderrRec=raws.get(base+"STDERR.txt");
 check("consumedcompletefiles:"+i,!!receiptRec&&!!markerRec&&!!sourceRec&&!!stdoutRec&&!!stderrRec);if(!receiptRec||!markerRec||!sourceRec||!stdoutRec||!stderrRec)continue;
 const receipt=JSON.parse(receiptRec.raw_utf8),mark=JSON.parse(markerRec.raw_utf8);
 check("rawreceiptbatch:"+i,eq(receipt,r));
 check("sourcemanifest:"+i,samePin(sourceRec.pin,s.source));
 check("markerexacttarget:"+i,eq(mark.target,s)&&mark.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&mark.reentry_allowed===false&&mark.unknown_outcome_requires_preservation===true);
 check("limits:"+i,eq(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200})&&eq(mark.limits,receipt.limits));
 check("once:"+i,receipt.original_invocations===1&&receipt.accepted_provider_invocations===0);
 check("exactcommand:"+i,mark.command.length===6&&mark.command[0].endsWith("/lean-4.19.0-linux/bin/lean")&&mark.command[1]==="-j"&&mark.command[2]==="1"&&mark.command[3]==="-o"&&mark.command[5]===s.relative_source);
 check("stdoutreceipt:"+i,receipt.stdout.bytes===stdoutRec.pin.bytes&&receipt.stdout.sha256===stdoutRec.pin.sha256);
 check("stderrreceipt:"+i,receipt.stderr.bytes===stderrRec.pin.bytes&&receipt.stderr.sha256===stderrRec.pin.sha256);
 if(r.status==="PASS"){
  pass.push(i);const a=ad.adoptions.find(x=>x.index===i),provider=reg.find(x=>x.module===s.module),installedRec=raws.get(base+"INSTALLED_SUPPLIER.json"),installed=installedRec?JSON.parse(installedRec.raw_utf8):null;
  check("PASScomplete:"+i,r.exit_code===0&&r.adoptable_object===true&&r.candidate_object.bytes>0&&!!a&&!!installed);
  check("PASSonlystandardaxioms:"+i,r.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  check("PASSorderedaudits:"+i,eq(r.printed_axioms.map(x=>x.declaration),s.audits));
  const printed=[...stdoutRec.raw_utf8.matchAll(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/gm)].map(x=>({declaration:x[1],axioms:x[2]?x[2].split(",").map(t=>t.trim()):[]}));
  check("PASSrawprintedexact:"+i,eq(printed,r.printed_axioms));
  check("PASSnocanaryerror:"+i,!/\berror:|\bsorryAx\b/.test(stdoutRec.raw_utf8)&&stderrRec.raw_utf8==="");
  check("PASSsourceimports:"+i,eq([...sourceRec.raw_utf8.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),s.imports));
  const shortAudits=[...sourceRec.raw_utf8.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
  check("PASSsourceauditcommands:"+i,eq(shortAudits,s.audits.map(x=>x.split(".").at(-1))));
  check("PASSnoadmissioncode:"+i,!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(sourceRec.raw_utf8.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  check("PASSprovideridentity:"+i,provider&&eq(provider,a.provider)&&samePin(provider.source,s.source)&&eq(provider.imports,s.imports)&&samePin(provider.object,r.candidate_object));
  check("PASSreceiptprovider:"+i,provider&&samePin(provider.provider.receipt,receiptRec.pin)&&provider.provider.original_run===52752602711&&provider.provider.original_job===163273043091&&provider.provider.kind==="direct_authenticated_git_blob");
  check("PASSinstalled:"+i,installed&&installed.module===s.module&&samePin(installed.object,r.candidate_object)&&samePin(installed.source,s.source)&&eq(installed.audits,r.printed_axioms)&&installed.accepted_provider_invocations===0);
  const objpath=base+s.module.split(".").at(-1)+".olean";
  check("PASSobjectpublished:"+i,samePin(files.get(objpath),r.candidate_object)&&samePin(published.get(objpath),r.candidate_object));
  check("PASSadoptionrecord:"+i,a&&samePin(a.original_receipt,receiptRec.pin)&&samePin(a.source_consumed,markerRec.pin)&&samePin(a.installed_supplier,installedRec?.pin)&&samePin(a.stdout,stdoutRec.pin)&&samePin(a.stderr,stderrRec.pin)&&eq(a.audits,s.audits));
  auditCount+=r.printed_axioms.length;newBytes+=r.candidate_object.bytes;
 }else{rejected.push(i);check("REJECTEDunadopted:"+i,r.status==="REJECTED"&&r.exit_code!==0&&!r.adoptable_object&&!ad.adoptions.some(x=>x.index===i)&&!reg.some(x=>samePin(x.source,s.source)));}
}
check("18PASS8REJECT46UNINVOKED",pass.length===18&&rejected.length===8&&uninvoked.length===46);
check("118cleanaudits",auditCount===118);
check("exact26appended",eq(led.consumed_source_ids.slice(556),consumed));
check("recordconsumedexact",eq(rec.consumed_source_ids,consumed));
check("recorduninvokedexact",eq(rec.uninvoked_source_ids,uninvoked));
check("adoptionindicesexact",eq(ad.adopted_source_indices,pass));
check("noextraadoptions",ad.adoptions.length===18&&ad.unadopted_pass_sources.length===0);
check("append18providers",eq(reg.slice(941),ad.adoptions.map(x=>x.provider)));
check("newobjectbytes",newBytes===17295496&&ad.new_object_bytes===newBytes);
check("totalobjectbytes",reg.reduce((n,p)=>n+p.object.bytes,0)===565888560);
check("wholeziporiginal",pub.native_run===52752602711&&pub.native_job===163273043091&&pub.native_head==="9bb2caba419cec1a441a3d6c8eec1274cf2b497d"&&pub.compiler_or_provider_invocations===0);
return{schema:"P196_ROOT_ORIGINAL55_INDEPENDENT_VERIFICATION_V1",status:"READ_ONLY_REVIEW",original_run:52752602711,original_job:163273043091,manifest:load("native55_frozen_manifest_pin"),proposal:load("native55_proposed_adoption_pin"),source_evidence:load("native55_source_evidence_pin"),registry:load("registry959_pin"),ledger:load("consumption582_pin"),checks,failed_checks:checks.filter(x=>!x.pass),counts:{checks:checks.length,pass:pass.length,rejected:rejected.length,uninvoked:uninvoked.length,clean_audits:auditCount,new_object_bytes:newBytes,providers:reg.length,consumed:led.consumed_source_ids.length},scope:"Independent exact receipt/source/marker/stream/registry/ledger checks. Binary object custody is tied to the frozen, independently reviewed evidence publisher and its complete original ZIP/index/publication. No source/compiler/provider reentry. Conditional theorem statements retain the previously reviewed frozen55 source bodies; P196 remains OPEN."};
}
