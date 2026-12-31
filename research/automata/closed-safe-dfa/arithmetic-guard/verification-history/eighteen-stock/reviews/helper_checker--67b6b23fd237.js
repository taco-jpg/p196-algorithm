function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function reviewGuard13Restorer(I,H){
const checks=[],ck=(id,p)=>checks.push({id,pass:!!p}),eq=H.equal,d=I.descriptor,iv=I.inverse,bag=I.texts;
const pin=(id,raw,p)=>{const q=H.textPin(raw);for(const k of ["git_blob","bytes","sha256"])ck(id+"."+k,q[k]===p[k]);};
const raw=p=>bag[p.git_blob].raw,js=p=>JSON.parse(raw(p));
pin("helper",I.helper,iv.after);pin("donor",iv.before_source,iv.before);
ck("donor.completeFunctionInExecutedGuard12",I.parent.includes(iv.before_source));
let a=iv.before_source;for(let i=0;i<iv.operations.length;i++){const o=iv.operations[i],p=o.before_start_utf16;ck("forward."+i,a.slice(p,p+o.before.length)===o.before);a=a.slice(0,p)+o.after+a.slice(p+o.before.length);}
ck("forward.whole",a===iv.after_source&&a===I.helper);for(let i=iv.operations.length-1;i>=0;i--){const o=iv.operations[i],p=o.after_start_utf16;ck("reverse."+i,a.slice(p,p+o.after.length)===o.after);a=a.slice(0,p)+o.before+a.slice(p+o.after.length);}ck("reverse.whole",a===iv.before_source);
const inv=js(d.inventory),review=js(d.root_custody_review),acceptance=js(d.root_acceptance),files=new Map(inv.files.map(f=>[f.path,{git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256}]));
ck("inventory.schema",inv.schema==="P196_ROOT_GUARD12_ORIGINAL_STREAM_INVENTORY_V1");ck("inventory.status",inv.status==="ALL_STREAM_FILES_RECOVERED_EXACTLY");ck("inventory578",inv.files.length===578&&files.size===578&&inv.counts.raw_files===578);ck("inventory4154617",inv.files.reduce((n,x)=>n+x.bytes,0)===4154617&&inv.counts.raw_bytes===4154617);
for(const[k,v]of Object.entries({run:d.original_run.run_id,job:d.original_run.job_id,head:d.original_run.head}))ck("inventory."+k,inv[k]===v);
for(const item of I.items){pin("text."+item.role,raw(item.pin),item.pin);if(item.path)ck("member."+item.role,eq(files.get(item.path),item.pin));}
ck("descriptor.schema",d.schema==="P196_ORIGINAL_GUARD13_EXACT_GUARD12_PASS_RESTORATION_V1");ck("descriptor.status",d.status==="COPY_SIX_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION");ck("descriptor.transport",d.transport==="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS");
for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes"])ck("descriptor."+k,d[k]===0);
ck("descriptor.noRetry",d.automatic_retry_allowed===false);ck("descriptor.noInventedChecker",d.separate_official_object_checker===false);
ck("review.schema",review.schema==="P196_ROOT_GUARD12_ACTUAL_REVIEW_V1"&&review.status==="PASS");ck("review.originalRun",review.run===d.original_run.run_id&&review.head===d.original_run.head);ck("review.133",review.checks.length===133&&review.counts.comparisons===133&&review.counts.findings===0&&review.checks.every(x=>x.pass===true));
for(const k of ["inventory","batch","cache"])ck("review."+k,eq(review[k],d[k]));
ck("acceptance.schema",acceptance.schema==="P196_ROOT_GUARD12_ACCEPTED_SIX_V1"&&acceptance.status==="ALL_SIX_ACTUAL_SOURCE_AND_TYPE_PASS");
for(const k of ["inventory","batch","cache"])ck("acceptance."+k,eq(acceptance[k],d[k]));
ck("acceptance.review",eq(acceptance.root_review,d.root_custody_review));ck("acceptance.noReplay",acceptance.provider_or_source_replay===0);
const controls=Object.fromEntries(Object.entries(d.control_members).map(([k,v])=>[k,js(v.pin)])),b=controls.batch,c=controls.cache,m=controls.manifest;
for(const[k,p]of Object.entries({batch:d.batch,cache:d.cache,manifest:d.original_manifest,selection:d.original_selection,authority:d.original_authority}))ck("controls."+k,eq(d.control_members[k].pin,p));
for(const[k,p]of Object.entries({controller:d.original_controller,authority:d.original_authority,manifest:d.original_manifest,selection:d.original_selection}))ck("activation."+k,eq(controls.activation[k],p));
for(const k of ["manifest","selection"])ck("authority."+k,eq(controls.authority[k],d["original_"+k]));
ck("batch.identity",b.run_id===d.original_run.run_id&&b.head===d.original_run.head&&b.attempt===1);ck("batch.sixPass",eq(b.results.map(r=>[r.index,r.status]),[0,1,2,3,4,5].map(i=>[i,"PASS"])));ck("batch.noUninvoked",eq(b.uninvoked,[]));
for(const[k,v]of Object.entries({source_compiler_invocations:6,new_guard_source_compiler_invocations:6,dependency_cache_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_fresh_objects_copied:37,prior_passed_type_audit_reexecutions:0,imported_type_audit_compiler_invocations:6}))ck("batch."+k,b[k]===v);
ck("cache37",c.copied_dependency_count===37&&c.restored_rows.length===37);ck("cache.new6",c.rows.length===0&&c.verified_new_guard_objects.length===6);
for(const[k,p]of Object.entries(d.prior_restorations))ck("prior."+k,eq(m[k],p));
ck("rows.indices",eq(d.rows.map(x=>x.index),[0,1,2,3,4,5])&&eq(d.rows.map(x=>x.restored_index),[37,38,39,40,41,42]));
const ready=new Map(c.restored_rows.map(x=>[x.module,x]));
const auditRows=t=>[...t.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(z=>({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(x=>x.trim()).filter(Boolean)}));
for(const r of d.rows){const n="row"+r.index,ad=acceptance.accepted[r.index],ev=r.evidence,te=r.type_evidence,p=js(r.receipt),q=js(r.qualified_receipt),consumed=js(ev.consumed.pin),started=js(ev.process_started.pin),ar=js(r.imported_type_receipt),entry=js(te.entry.pin);
for(const[k,v]of Object.entries(ad))ck(n+".admission."+k,eq(r[k],v));
for(const[k,pinVal]of Object.entries({source:r.source,object:r.object,receipt:r.receipt,qualified_receipt:r.qualified_receipt}))ck(n+".carrier."+k,eq(ev[k].pin,pinVal)&&eq(files.get(ev[k].path),pinVal));
ck(n+".target",eq(r.original_target,m.build_order[r.index]));ck(n+".typeDescriptor",eq(r.type_descriptor,m.new_source_public_type_audits[r.index]));ck(n+".orderedAudit",eq(r.audits,r.ordered_declarations)&&eq(r.audits,r.original_target.audits));
ck(n+".proofPass",p.status==="PASS"&&p.exit_code===0&&p.adoptable_object===true&&p.original_invocations===1);
for(const[k,v]of Object.entries({source:r.source,candidate_object:r.object,limits:m.limits,module:r.module}))ck(n+".proof."+k,eq(p[k],v));
ck(n+".proofCounters",p.dependency_cache_compiler_invocations===0&&p.new_guard_source_compiler_invocations===1);
ck(n+".emptyProofStderr",raw(ev.stderr.pin)==="");ck(n+".proofStdoutIdentity",eq({bytes:H.textPin(raw(ev.stdout.pin)).bytes,sha256:H.textPin(raw(ev.stdout.pin)).sha256},p.stdout));
const parsed=auditRows(raw(ev.stdout.pin));ck(n+".proofAuditExact",eq(parsed,p.printed_axioms)&&eq(p.printed_axioms,r.source_audits));ck(n+".proofAuditOrder",eq(parsed.map(x=>x.declaration),r.audits));ck(n+".proofAuditCount",parsed.length===r.source_audit_count);ck(n+".allowedProofAxioms",parsed.every(x=>x.axioms&&x.axioms.every(v=>["propext","Quot.sound","Classical.choice"].includes(v))));
ck(n+".consumedStatus",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.role==="new_guard_source"&&consumed.reentry_allowed===false);ck(n+".consumedTarget",eq(consumed.target,r.original_target)&&eq(consumed.limits,m.limits));
ck(n+".consumedCommand",consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command.at(-1)===r.original_target.relative_source);
ck(n+".processStarted",started.module===r.module&&eq(started.source,r.source)&&started.role==="new_guard_source"&&started.dependency_cache_compiler_invocations===0&&started.new_guard_source_compiler_invocations===1&&Number.isInteger(started.pid)&&started.pid>0);
ck(n+".typePass",ar.status==="PASS"&&ar.exit_code===0&&eq(ar.limits,m.limits));ck(n+".typeSource",eq(ar.source,r.type_descriptor.source)&&eq(te.source.pin,r.type_descriptor.source));ck(n+".typeCount",ar.public_type_count===r.imported_public_type_count&&ar.public_type_count===r.type_descriptor.public_type_count);
ck(n+".typeNoReplay",ar.original_subject_proof_recompilations===0&&ar.accepted_provider_source_invocations===0&&ar.separate_official_object_checker===false);
ck(n+".typeReceiptInBatch",b.imported_type_audit_results.some(x=>eq(x,ar)));ck(n+".typeStdout",eq(H.textPin(raw(te.stdout.pin)),ar.stdout));ck(n+".typeStderr",raw(te.stderr.pin)==="");
const ta=auditRows(raw(te.stdout.pin));ck(n+".typeAudits",eq(ta,ar.printed_axioms)&&eq(ta.map(x=>x.declaration),r.type_descriptor.audits));ck(n+".typeEntry",eq(entry.source,ar.source)&&eq(entry.command,ar.command)&&eq(entry.limits,m.limits)&&entry.accepted_provider_source_invocations===0&&entry.original_subject_proof_recompilations===0&&entry.automatic_retry_allowed===false);
ck(n+".qualifiedWhole",eq(q,b.results[r.index])&&q.status==="PASS"&&q.usable_fresh_object===true&&eq(q.original,p)&&eq(q.imported_type_audit,ar));
ck(n+".newCacheWhole",eq(c.verified_new_guard_objects[r.index],{module:r.module,fresh:{index:r.index,source:r.source,object:r.object,origin:"ORIGINAL_GUARD12_SOURCE_BUILD"}}));
ck(n+".evidenceKind",r.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE"&&q.evidence_kind===r.evidence_kind&&r.original_target.evidence_kind===r.evidence_kind);
const imports=[...raw(ev.source.pin).matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck(n+".imports",eq(imports,r.imports)&&eq(imports,r.original_target.imports));for(const im of imports)ck(n+".readyImport."+im,ready.has(im)||im==="Std");
ck(n+".freshModule",!ready.has(r.module));ready.set(r.module,r);
}
ck("sum43",ready.size===43);ck("sumNewBytes",d.rows.reduce((n,r)=>n+r.object.bytes,0)===1402960);ck("sumPoolBytes",[...ready.values()].reduce((n,r)=>n+r.object.bytes,0)===37337464);ck("sum29audits",d.rows.reduce((n,r)=>n+r.source_audit_count,0)===29);ck("sum36types",d.rows.reduce((n,r)=>n+r.imported_public_type_count,0)===36);
return{schema:"P196_GUARD13_INDEPENDENT_HELPER_CHECKS_V1",comparisons:checks.length,checks,open_findings:checks.filter(x=>!x.pass),scope:"Exact current helper derivation and authenticated original text/data joins only; no Python/Lean execution or binary-object acquisition.",execution:{controller:0,helper:0,source:0,provider:0,original_endpoint_requests:0,binary_object_reads:0}};
}
