const H=(()=>{
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}


return {textPin,equal};
})();
const run=function run(M,H){
 const results=[],ck=(id,v)=>results.push({id,pass:!!v}),eq=H.equal;
 const pin=x=>x?{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}:null,same=(a,b)=>eq(pin(a),pin(b));
 const D=M.descriptor,I=M.inventory,R=M.review,A=M.acceptance,T=M.texts;
 const read=p=>T[p.git_blob].raw,J=p=>JSON.parse(read(p)),member=x=>read(x.pin);
 const B=J(D.batch),C=J(D.cache),O=J(D.original_manifest),controls=Object.fromEntries(Object.entries(D.control_members).map(([k,v])=>[k,JSON.parse(member(v))]));
 function invert(s,ops,side){const key=side==="before"?"before_start_utf16":"after_start_utf16",to=side==="before"?"after":"before";for(const o of (side==="before"?ops:[...ops].reverse())){ck("inverse."+side+"."+o[key],s.slice(o[key],o[key]+o[side].length)===o[side]);s=s.slice(0,o[key])+o[to]+s.slice(o[key]+o[side].length);}return s;}
 ck("helper-after-whole",M.inverse.after_utf8===M.helper&&same(H.textPin(M.helper),M.inverse.after_component));
 ck("helper-before-whole",M.inverse.before_utf8===M.before&&same(H.textPin(M.before),M.inverse.before_component));
 ck("donor-whole-identity",same(H.textPin(M.donor),M.inverse.donor_controller));ck("donor-retains-old-helper",M.donor.includes(M.before));
 ck("39-whole-edit-regions",M.inverse.operations.length===39);ck("whole-forward",invert(M.before,M.inverse.operations,"before")===M.helper);ck("whole-reverse",invert(M.helper,M.inverse.operations,"after")===M.before);
 ck("exact-new-function-name",M.helper.startsWith("def restore_original_guard16_passes(m,imports,prior_ready):"));
 ck("no-process-or-original-request-call",!/(?:\bsubprocess\.|\bPopen\s*\(|\binvoke\s*\(|\brun_imported_type_audit\s*\(|\burlopen\s*\(|\brequests\.|\burllib\.)/.test(M.helper));
 ck("exclusive-copy-path",M.helper.includes('with dest.open("xb") as f:')&&M.helper.includes('not dest.exists()')&&M.helper.includes('dest.chmod(0o444)'));
 ck("readback-before-readiness",M.helper.indexOf('check(dest.read_bytes(),row["object"]')<M.helper.indexOf('ready[row["module"]]'));
 ck("descriptor-kind",D.schema==="P196_ORIGINAL_GUARD17_EXACT_GUARD16_PASS_RESTORATION_V1"&&D.status==="COPY_FIVE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION");
 ck("descriptor-transport",D.transport==="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS");
 for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes"])ck("descriptor-zero."+k,D[k]===0);
 ck("no-retry-or-independent-checker",D.automatic_retry_allowed===false&&D.separate_official_object_checker===false);
 ck("origin-run",eq(D.original_run,{run_id:53001143093,job_id:164107368546,head:"778911abb987b9c3b064533dc154cd1f4640f802",attempt:1}));
 ck("inventory-origin",I.run_id===D.original_run.run_id&&I.job_id===D.original_run.job_id&&I.head===D.original_run.head);
 ck("inventory-complete-count",I.file_count===811&&I.files.length===811&&I.chunk_count===932);
 ck("inventory-raw-bytes",I.files.reduce((s,x)=>s+x.pin.bytes,0)===I.raw_bytes&&I.raw_bytes===6679597);
 ck("inventory-endpoint-dictionary",eq(I.original_endpoint_acquisitions,{metadata:1,job_log:1,artifact_metadata:1})&&I.original_run_reexecutions===0);
 const inv=new Map(I.files.map(x=>[x.path,x.pin]));ck("inventory-unique-paths",inv.size===811);
 for(const x of M.targets){ck("text."+x.pin.git_blob+".identity",same(H.textPin(read(x.pin)),x.pin));ck("text."+x.pin.git_blob+".full-readback",T[x.pin.git_blob].readback===true);}
 ck("review-schema",R.schema==="P196_ROOT_GUARD16_NATIVE_REVIEW_V1");ck("review-158-all-pass",R.comparisons===158&&R.checks.length===158&&R.checks.every(x=>x.pass===true)&&eq(R.findings,[]));
 ck("review-call-counts",R.source_invocations===7&&R.type_invocations===5&&R.provider_replay===0&&R.original_source_replay===0);
 ck("review-accepted-list",eq(R.accepted,D.rows.map(r=>r.module)));ck("review-failed-list",eq(R.source_failed,D.original_failed.map(r=>r.module)));
 ck("review-nothing-held-or-uninvoked",eq(R.type_held,[])&&eq(R.uninvoked,[]));
 ck("review-audit-type-counts",R.accepted_public_types===53&&R.clean_source_audits===44);
 ck("acceptance-schema-status",A.schema==="P196_ROOT494839_GUARD16_ACCEPTED_FIVE_V1"&&A.status==="FIVE_ACTUAL_FULL_PASSES_TWO_MEASURED_SOURCE_FAILURES");
 for(const[k,v]of[["root_review",D.root_custody_review],["inventory",D.inventory],["batch",D.batch],["cache",D.cache]])ck("acceptance."+k,eq(A[k],v));
 ck("admission-counts",eq(A.counts,{prior_providers:54,new_providers:5,total_providers:59,new_object_bytes:2777352,total_object_bytes:45115904,new_source_audits:44,total_source_audits:536,new_public_types:53,total_public_types:520,held_objects:0}));
 ck("excluded-original-failures",eq(A.failed,D.original_failed)&&D.original_failed.length===2&&eq(A.held,[])&&eq(A.uninvoked,[])&&eq(D.original_held,[])&&eq(D.original_uninvoked,[]));
 ck("root-adoption-zero-replay",A.provider_or_source_replay===0);
 for(const[k,v]of Object.entries(D.control_members))ck("control-inventory."+k,same(inv.get(v.path),v.pin));
 for(const[k,p]of[["batch",D.batch],["cache",D.cache],["manifest",D.original_manifest],["selection",D.original_selection],["authority",D.original_authority]])ck("control-pin."+k,eq(D.control_members[k].pin,p));
 for(const[k,p]of[["controller",D.original_controller],["authority",D.original_authority],["manifest",D.original_manifest],["selection",D.original_selection]])ck("activation-pin."+k,eq(controls.activation[k],p));
 ck("authority-source-selection",eq(controls.authority.manifest,D.original_manifest)&&eq(controls.authority.selection,D.original_selection));
 ck("batch-source-selection",eq(B.manifest,D.original_manifest)&&eq(B.selection,D.original_selection));
 ck("batch-origin",B.run_id===D.original_run.run_id&&B.head===D.original_run.head&&B.attempt===1);
 ck("batch-seven-indexes",eq(B.results.map(x=>x.index),[0,1,2,3,4,5,6]));
 ck("batch-original-statuses",eq(B.results.map(x=>x.status),["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED"]));
 ck("batch-original-call-counts",B.source_compiler_invocations===7&&B.new_guard_source_compiler_invocations===7&&B.dependency_cache_compiler_invocations===0&&B.restored_provider_compiler_invocations===0&&B.prior_fresh_objects_copied===54&&B.prior_passed_type_audit_reexecutions===0&&B.imported_type_audit_compiler_invocations===5);
 ck("cache-row-shape",C.copied_dependency_count===54&&C.restored_rows.length===54&&eq(C.rows,[])&&C.verified_new_guard_objects.length===5);
 ck("original-runtime-limits",O.limits.timeout_seconds===1200&&O.limits.address_space_bytes===6442450944&&O.limits.jobs===1&&O.runtime.version.includes("4.19.0"));
 for(const[k,p]of Object.entries(D.prior_restorations))ck("prior-descriptor."+k,eq(O[k],p));
 ck("exact-five-source-indexes",eq(D.rows.map(r=>r.index),[0,2,3,4,5]));ck("exact-five-restored-indexes",eq(D.rows.map(r=>r.restored_index),[54,55,56,57,58]));
 let ready=new Map(C.restored_rows.map(r=>[r.module,r]));
 const audits=s=>[...s.matchAll(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]|'([^']+)'\s+does not depend on any axioms/g)].map(m=>({declaration:m[1]||m[3],axioms:m[1]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[]}));
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(const[position,row]of D.rows.entries()){
   const id="row"+row.index+".",raw=Object.fromEntries(Object.entries(row.evidence).filter(([k])=>k!=="object").map(([k,v])=>[k,member(v)])),typed=Object.fromEntries(Object.entries(row.type_evidence).map(([k,v])=>[k,member(v)]));
   const proof=JSON.parse(raw.receipt),qual=JSON.parse(raw.qualified_receipt),consumed=JSON.parse(raw.consumed),started=JSON.parse(raw.process_started),audit=JSON.parse(typed.receipt),entry=JSON.parse(typed.entry);
   ck(id+"root-exact-row",Object.entries(A.accepted[position]).every(([k,v])=>eq(row[k],v)));
   for(const[k,v]of Object.entries({...row.evidence,...Object.fromEntries(Object.entries(row.type_evidence).map(([k,v])=>["type_"+k,v]))}))ck(id+"member."+k,same(inv.get(v.path),v.pin));
   ck(id+"source-object-identities",same(row.evidence.source.pin,row.source)&&same(row.evidence.object.pin,row.object)&&eq(row.evidence.receipt.pin,row.receipt)&&eq(row.type_evidence.receipt.pin,row.imported_type_receipt));
   ck(id+"exact-type-source",same(row.type_descriptor.source,row.type_evidence.source.pin)&&eq(row.public_types.source,row.type_descriptor.source));
   ck(id+"original-audit-names",eq(row.audits,row.ordered_declarations)&&eq(row.audits,row.original_target.audits));
   ck(id+"actual-source-pass",proof.status==="PASS"&&proof.exit_code===0&&proof.adoptable_object===true&&proof.original_invocations===1&&eq(proof.source,row.source)&&proof.module===row.module&&eq(proof.candidate_object,row.object));
   ck(id+"actual-proof-limits-counts",eq(proof.limits,O.limits)&&proof.dependency_cache_compiler_invocations===0&&proof.new_guard_source_compiler_invocations===1);
   ck(id+"source-stdout-hash",H.textPin(raw.stdout).bytes===proof.stdout.bytes&&H.textPin(raw.stdout).sha256===proof.stdout.sha256);
   ck(id+"source-empty-stderr",raw.stderr===""&&proof.stderr.bytes===0&&proof.stderr.sha256===H.textPin("").sha256);
   const pa=audits(raw.stdout);ck(id+"source-audit-parser",eq(pa,proof.printed_axioms)&&eq(pa,row.source_audits));
   ck(id+"source-allowed-audit-order",eq(pa.map(x=>x.declaration),row.audits)&&pa.length===row.source_audit_count&&pa.every(x=>x.axioms.every(a=>allowed.has(a))));
   ck(id+"consumed-status",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&eq(consumed.target,row.original_target)&&eq(consumed.limits,O.limits)&&consumed.role==="new_guard_source"&&consumed.reentry_allowed===false);
   ck(id+"consumed-command",consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command.at(-1)===row.original_target.relative_source);
   ck(id+"original-process-entry",started.module===row.module&&eq(started.source,row.source)&&started.role==="new_guard_source"&&started.dependency_cache_compiler_invocations===0&&started.new_guard_source_compiler_invocations===1&&Number.isInteger(started.pid)&&started.pid>0);
   ck(id+"actual-type-pass",audit.status==="PASS"&&audit.exit_code===0&&eq(audit.limits,O.limits)&&eq(audit.source,row.type_descriptor.source)&&audit.public_type_count===row.imported_public_type_count&&row.imported_public_type_count===row.type_descriptor.public_type_count);
   ck(id+"type-zero-proof-replay",audit.original_subject_proof_recompilations===0&&audit.accepted_provider_source_invocations===0&&audit.separate_official_object_checker===false);
   ck(id+"actual-type-in-batch",B.imported_type_audit_results.some(x=>eq(x,audit)));
   ck(id+"type-streams",typed.stderr===""&&same(H.textPin(typed.stdout),audit.stdout)&&same(H.textPin(typed.stderr),audit.stderr));
   const ta=audits(typed.stdout);ck(id+"type-audit-parser",eq(ta,audit.printed_axioms)&&eq(ta.map(x=>x.declaration),row.type_descriptor.audits)&&ta.every(x=>x.axioms.every(a=>allowed.has(a))));
   ck(id+"exact-type-entry",eq(entry.source,audit.source)&&eq(entry.command,audit.command)&&eq(entry.limits,O.limits)&&entry.accepted_provider_source_invocations===0&&entry.original_subject_proof_recompilations===0&&entry.automatic_retry_allowed===false);
   ck(id+"qualified-source-type-pass",eq(qual,B.results.find(r=>r.index===row.index))&&qual.status==="PASS"&&qual.usable_fresh_object===true&&eq(qual.original,proof)&&eq(qual.imported_type_audit,audit));
   ck(id+"actual-original-target",eq(row.original_target,O.build_order[row.index])&&eq(row.type_descriptor,O.new_source_public_type_audits[row.index]));
   ck(id+"actual-fresh-object",eq(C.verified_new_guard_objects[position],{module:row.module,fresh:{index:row.index,source:row.source,object:row.object,origin:"ORIGINAL_GUARD16_SOURCE_BUILD"}}));
   ck(id+"evidence-kind",row.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE"&&qual.evidence_kind===row.evidence_kind&&row.original_target.evidence_kind===row.evidence_kind);
   const imports=[...raw.source.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));ck(id+"source-imports",eq(imports,row.imports)&&eq(imports,row.original_target.imports));
   ck(id+"dependencies-already-ready",imports.every(x=>ready.has(x)||x==="Std"||x==="Init"));
   ck(id+"no-existing-provider-replaced",!ready.has(row.module));ready.set(row.module,row);
 }
 ck("five-object-bytes",D.rows.reduce((s,r)=>s+r.object.bytes,0)===2777352);
 ck("59-exact-ready-objects",ready.size===59&&[...ready.values()].reduce((s,r)=>s+r.object.bytes,0)===45115904);
 ck("44-source-audits-53-types",D.rows.reduce((s,r)=>s+r.source_audit_count,0)===44&&D.rows.reduce((s,r)=>s+r.imported_public_type_count,0)===53);
 for(const[j,i]of[1,6].entries()){const r=D.original_failed[j],br=B.results[i];ck("failed"+i+".excluded",!ready.has(r.module)&&br.original.status==="REJECTED"&&br.usable_fresh_object===false&&eq(br.source,r.source));ck("failed"+i+".original-receipt",J(r.receipt).status==="REJECTED"&&J(r.receipt).original_invocations===1&&eq(J(r.receipt),J(r.qualified_receipt).original));}
 return {schema:"P196_GUARD17_FIVE_OBJECT_HELPER_INDEPENDENT_CHECKS_V1",comparisons:results.length,open_findings:results.filter(x=>!x.pass).length,checks:results,execution:{helper:0,source:0,provider:0,driver:0,original_endpoint:0,binary_acquisition:0}};
};
function check(material){return run(material,H);}
