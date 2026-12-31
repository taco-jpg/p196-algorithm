function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function guard11HelperChecks(q,H){
 const rows=[];const c=(label,pass)=>rows.push({label,pass:!!pass});
 const eq=H.equal,pin=H.textPin;
 const get=p=>{const w=q.bag[p.git_blob];if(!w)throw Error("missing text "+p.git_blob);return w.raw;};
 const obj=p=>JSON.parse(get(p)),d=JSON.parse(q.descriptor.raw),m=JSON.parse(q.manifest.raw);
 const inventory=obj(d.inventory),review=obj(d.root_custody_review),acceptance=obj(d.root_acceptance);
 const controls=Object.fromEntries(Object.entries(d.control_members).map(([k,v])=>[k,obj(v.pin)]));
 const b=controls.batch,cache=controls.cache,original=controls.manifest;
 const imports=s=>[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
 const parsedAxioms=s=>[...s.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(v=>v.trim()).filter(Boolean)}));
 for(const [sha,w] of Object.entries(q.bag)){c("text hash "+sha,eq(pin(w.raw),w.pin));c("text Git key "+sha,sha===w.pin.git_blob);}
 c("helper full pin",eq(pin(q.helper.raw),q.helper.pin));
 c("descriptor full pin",eq(pin(q.descriptor.raw),q.descriptor.pin));
 c("three exact raw-object copy descriptor",d.schema==="P196_ORIGINAL_GUARD11_EXACT_GUARD10_PASS_RESTORATION_V1"&&d.status==="COPY_THREE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION"&&d.transport==="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS");
 for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes"])c("descriptor zero "+k,d[k]===0);
 c("descriptor no retry or invented checker",d.automatic_retry_allowed===false&&d.separate_official_object_checker===false);
 c("original run identity",eq(d.original_run,{run_id:52968982137,job_id:164000047962,head:"7f16d41ada8a8251642552b82b7c5ffc237752c1",attempt:1}));
 c("inventory count",inventory.files.length===463&&inventory.counts.files===463);
 c("inventory byte total",inventory.files.reduce((n,r)=>n+r.bytes,0)===3313843&&inventory.counts.bytes===3313843);
 c("inventory original run",inventory.run===d.original_run.run_id&&inventory.job===d.original_run.job_id&&inventory.head===d.original_run.head);
 c("inventory complete custody status",inventory.status==="ALL_RAW_FILES_DECODED_HASH_VERIFIED_AND_REMOTELY_PUBLISHED");
 const indexed=Object.fromEntries(inventory.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
 c("unique463 member paths",Object.keys(indexed).length===463);
 c("Root custody closed",review.status==="CLOSED_0_OPEN_FINDINGS"&&review.open_findings===0&&review.checks.every(x=>x.pass===true));
 for(const k of ["inventory","batch","cache"])c("Root review binding "+k,eq(review[k],d[k]));
 c("Root qualified pool",eq(review.qualified_pool,{objects:34,bytes:34169576,source_audits:350,imported_public_types:293}));
 c("Root acceptance schema",acceptance.schema==="P196_ROOT494839_GUARD10_ACCEPTED3_V1"&&acceptance.status==="ACTUAL_ORIGINAL_SOURCE_AND_IMPORTED_TYPE_PASS");
 c("Root acceptance origin",acceptance.run===d.original_run.run_id&&acceptance.job===d.original_run.job_id);
 c("Root acceptance custody",eq(acceptance.custody_review,d.root_custody_review));
 c("Root exact admitted rows",eq(acceptance.accepted,review.accepted)&&acceptance.accepted.length===3);
 c("Root acceptance pool",eq(acceptance.qualified_pool,review.qualified_pool));
 for(const[k,v]of Object.entries(d.control_members))c("original control member "+k,eq(indexed[v.path],v.pin));
 for(const k of ["controller","authority","manifest","selection"])c("executed activation "+k,eq(controls.activation[k],d["original_"+k]));
 c("executed authority manifest",eq(controls.authority.manifest,d.original_manifest));
 c("executed authority selection",eq(controls.authority.selection,d.original_selection));
 c("actual result order",eq(b.results.map(r=>r.index),[0,1,2,3]));
 c("actual result statuses",eq(b.results.map(r=>r.status),["PASS","PASS","REJECTED","PASS"]));
 c("actual no uninvoked",eq(b.uninvoked,[]));
 c("actual run/head/attempt",b.run_id===d.original_run.run_id&&b.head===d.original_run.head&&b.attempt===1);
 c("actual input binding",eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));
 for(const[k,v]of Object.entries({source_compiler_invocations:4,new_guard_source_compiler_invocations:4,dependency_cache_compiler_invocations:0,restored_provider_compiler_invocations:0,prior_fresh_objects_copied:31,prior_passed_type_audit_reexecutions:0,imported_type_audit_compiler_invocations:3}))c("actual count "+k,b[k]===v);
 c("original cache copy31",cache.copied_dependency_count===31&&cache.restored_rows.length===31&&cache.rows.length===0&&cache.verified_new_guard_objects.length===3);
 c("unchanged runtime",eq(original.runtime,m.runtime));
 c("unchanged limits",eq(original.limits,m.limits));
 for(const[k,v]of Object.entries(d.prior_restorations))c("prior descriptor "+k,eq(original[k],v)&&eq(m[k],v));
 c("restored indices",eq(d.rows.map(r=>r.restored_index),[31,32,33]));
 c("original selected indices",eq(d.rows.map(r=>r.index),[0,1,3]));
 const graph=obj(m.current_dependency_bindings);
 const seen=new Set(graph.providers.slice(0,31).map(r=>r.module));
 c("preserved graph prior31 distinct",seen.size===31);
 for(let i=0;i<d.rows.length;i++){
  const r=d.rows[i],pre="row "+r.index+" ";
  c(pre+"full admitted dictionary",Object.entries(acceptance.accepted[i]).every(([k,v])=>eq(r[k],v)));
  for(const[k,v]of Object.entries(r.evidence))c(pre+"original proof carrier "+k,eq(indexed[v.path],v.pin));
  for(const[k,v]of Object.entries(r.type_evidence))c(pre+"original type carrier "+k,eq(indexed[v.path],v.pin));
  for(const[k,target]of Object.entries({source:r.source,object:r.object,receipt:r.receipt,qualified_receipt:r.qualified_receipt}))c(pre+"carrier identity "+k,eq(r.evidence[k].pin,target));
  c(pre+"type receipt identity",eq(r.type_evidence.receipt.pin,r.imported_type_receipt));
  c(pre+"type source identity",eq(r.type_evidence.source.pin,r.type_descriptor.source));
  const proof=obj(r.receipt),qual=obj(r.qualified_receipt),audit=obj(r.imported_type_receipt);
  const consumed=obj(r.evidence.consumed.pin),started=obj(r.evidence.process_started.pin),entry=obj(r.type_evidence.entry.pin);
  c(pre+"proof status",proof.status==="PASS"&&proof.exit_code===0&&proof.adoptable_object===true);
  c(pre+"proof source module",eq(proof.source,r.source)&&proof.module===r.module);
  c(pre+"proof exact object",eq(proof.candidate_object,r.object));
  c(pre+"proof limits",eq(proof.limits,m.limits));
  c(pre+"proof one source zero providers",proof.original_invocations===1&&proof.new_guard_source_compiler_invocations===1&&proof.dependency_cache_compiler_invocations===0);
  for(const kind of ["stdout","stderr"]){const s=get(r.evidence[kind].pin),p=pin(s);c(pre+"proof "+kind+" recorded bytes",eq(proof[kind],{bytes:p.bytes,sha256:p.sha256}));}
  c(pre+"proof stderr empty",get(r.evidence.stderr.pin)==="");
  c(pre+"proof actual parsed axioms",eq(parsedAxioms(get(r.evidence.stdout.pin)),proof.printed_axioms));
  c(pre+"proof audit order",eq(proof.printed_axioms.map(x=>x.declaration),r.audits)&&eq(r.audits,r.ordered_declarations)&&eq(r.audits,r.original_target.audits));
  c(pre+"proof allowed axioms",proof.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  c(pre+"consumed before entry",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&consumed.unknown_outcome_requires_preservation===true);
  c(pre+"consumed full target",eq(consumed.target,r.original_target));
  c(pre+"consumed command",consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command[5]===r.original_target.relative_source);
  c(pre+"consumed limits role",eq(consumed.limits,m.limits)&&consumed.role==="new_guard_source");
  c(pre+"original process identity",started.module===r.module&&eq(started.source,r.source)&&started.role==="new_guard_source"&&Number.isInteger(started.pid)&&started.pid>0);
  c(pre+"original process counts",started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0);
  c(pre+"type PASS",audit.status==="PASS"&&audit.exit_code===0);
  c(pre+"type exact identity and limits",eq(audit.source,r.type_descriptor.source)&&eq(audit.limits,m.limits));
  c(pre+"type no proof recompile",audit.original_subject_proof_recompilations===0&&audit.accepted_provider_source_invocations===0&&audit.separate_official_object_checker===false);
  c(pre+"type count",audit.public_type_count===r.imported_public_type_count&&r.imported_public_type_count===r.type_descriptor.public_type_count);
  c(pre+"type exact batch member",b.imported_type_audit_results.some(x=>eq(x,audit)));
  for(const kind of ["stdout","stderr"]){const s=get(r.type_evidence[kind].pin),p=pin(s);c(pre+"type "+kind+" recorded bytes",eq(audit[kind],p));}
  c(pre+"type stderr empty",get(r.type_evidence.stderr.pin)==="");
  c(pre+"type parsed ordered axioms",eq(parsedAxioms(get(r.type_evidence.stdout.pin)),audit.printed_axioms)&&eq(audit.printed_axioms.map(x=>x.declaration),r.type_descriptor.audits));
  c(pre+"type allowed axioms",audit.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  c(pre+"type original entry",eq(entry.source,audit.source)&&eq(entry.command,audit.command)&&eq(entry.limits,m.limits)&&entry.automatic_retry_allowed===false&&entry.accepted_provider_source_invocations===0&&entry.original_subject_proof_recompilations===0);
  c(pre+"qualified actual source+type",qual.status==="PASS"&&qual.usable_fresh_object===true&&eq(qual.original,proof)&&eq(qual.imported_type_audit,audit));
  c(pre+"qualified original result",eq(qual,b.results.find(x=>x.index===r.index)));
  c(pre+"complete original target",eq(r.original_target,original.build_order[r.index]));
  c(pre+"original type descriptor",eq(r.type_descriptor,original.new_source_public_type_audits[r.index]));
  c(pre+"cache exact object",eq(cache.verified_new_guard_objects[i],{module:r.module,fresh:{index:r.index,source:r.source,object:r.object,origin:"ORIGINAL_GUARD10_SOURCE_BUILD"}}));
  c(pre+"evidence scope",r.evidence_kind===qual.evidence_kind&&r.evidence_kind===r.original_target.evidence_kind);
  c(pre+"source imports exact",eq(imports(get(r.source)),r.imports)&&eq(r.imports,r.original_target.imports));
  c(pre+"imports precede copied object",r.imports.every(n=>seen.has(n)||["Std","Lean"].includes(n)));
  c(pre+"no replaced ready module",!seen.has(r.module));seen.add(r.module);
  c(pre+"graph copied object",eq(graph.providers[31+i].source,r.source)&&eq(graph.providers[31+i].object,r.object)&&graph.providers[31+i].module===r.module);
  if(r.index===3)c(pre+"probe remains bounded computation",r.evidence_kind==="BOUNDED_COMPUTATIONAL_EVIDENCE_NO_THEOREM"&&r.source_audit_count===0&&r.audits.length===0&&r.imported_public_type_count===4&&eq(d.historical_computational_probe,original.computational_probe)&&d.historical_computational_probe.theorem_count===0&&d.historical_computational_probe.stdout_role==="BOUNDED_COMPUTATIONAL_EVIDENCE_NOT_KERNEL_THEOREM");
 }
 c("34 distinct after copying",seen.size===34);
 c("three added object bytes",d.rows.reduce((n,r)=>n+r.object.bytes,0)===980944);
 c("full copied pool bytes",graph.providers.reduce((n,r)=>n+r.object.bytes,0)===34169576);
 c("added12 audits",d.rows.reduce((n,r)=>n+r.source_audit_count,0)===12);
 c("added18 types",d.rows.reduce((n,r)=>n+r.imported_public_type_count,0)===18);
 const inv=JSON.parse(q.inverse.raw);let fw=inv.before.source_text;
 for(let i=0;i<inv.edits.length;i++){const e=inv.edits[i],p=e.before_start_utf16;c("sequential helper forward "+i,fw.slice(p,p+e.before.length)===e.before);fw=fw.slice(0,p)+e.after+fw.slice(p+e.before.length);}
 c("helper whole forward",fw===q.helper.raw&&fw===inv.after.source_text);
 let rv=inv.after.source_text;for(let i=inv.edits.length-1;i>=0;i--){const e=inv.edits[i],p=e.after_start_utf16;c("sequential helper reverse "+i,rv.slice(p,p+e.after.length)===e.after);rv=rv.slice(0,p)+e.before+rv.slice(p+e.after.length);}
 c("helper whole reverse",rv===inv.before.source_text);
 c("helper original/source pins",eq(pin(inv.before.source_text),inv.before.pin)&&eq(pin(inv.after.source_text),inv.after.pin));
 c("copy-only helper process boundary",!/\b(?:subprocess|Popen|invoke_original_guard|import_type_audit|download)\s*\(/.test(q.helper.raw));
 c("object exclusive create read-only final hash",q.helper.raw.includes('with dest.open("xb") as f:')&&q.helper.raw.includes('dest.chmod(0o444);check(dest.read_bytes(),row["object"]'));
 c("original streams written separately",q.helper.raw.includes('if k!="object"')&&q.helper.raw.includes('"ORIGINAL_"+kind.upper()+".txt"'));
 return {schema:"P196_GUARD11_INDEPENDENT_HELPER_STATIC_CHECKS_V1",comparison_count:rows.length,open_findings:rows.filter(x=>!x.pass),checks:rows,source_execution:0,provider_execution:0,helper_execution:0,binary_acquisition:0,endpoint_acquisition:0};
}
