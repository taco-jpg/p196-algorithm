(()=>{
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

const run=(function guard6QuarantineReview(P,H){
 const rows=[]; const ck=(name,ok)=>{rows.push({name,pass:!!ok});};
 const eq=(a,b)=>H.equal(a,b);const get=sha=>P.bag[sha].raw;const J=p=>JSON.parse(get(typeof p==="string"?p:p.git_blob));
 const d=J(P.descriptor),iv=J(P.inverse),src=get(P.helper);
 const prior=J(d.original_manifest),sel=J(d.original_selection),batch=J(d.batch),cache=J(d.cache),inv=J(d.inventory),r=J(d.root_custody_review);
 for(const [sha,v] of Object.entries(P.bag)){ck("complete text identity "+sha,eq(H.textPin(v.raw),v.pin)&&sha===v.pin.git_blob);ck("text full readback "+sha,v.readback===true);}
 ck("helper whole additive before empty",iv.complete_before==="");
 ck("helper whole additive after exact",iv.complete_after===src);
 ck("helper one exact addition",iv.operations.length===1&&iv.operations[0].offset===0&&iv.operations[0].before===""&&iv.operations[0].after===src);
 ck("helper reverse empty",src.slice(iv.operations[0].after.length)==="");
 ck("helper pin",eq(iv.current_helper,H.textPin(src)));
 ck("parent exact frozen Guard5",eq(iv.parent_controller,d.original_controller)&&d.original_controller.git_blob==="41848d1599c00317a66c7a38c878e1cd2f9f6951");
 ck("descriptor pin",eq(iv.descriptor,P.bag[P.descriptor].pin));
 ck("original quarantine descriptor",d.schema==="P196_ORIGINAL_GUARD6_QUARANTINED_GUARD5_OBJECT_V1"&&d.status==="COPY_ORIGINAL_OBJECT_THEN_REQUIRE_FRESH_IMPORTED_TYPE_AUDIT");
 ck("exact original run job head attempt",d.run_id===52946897886&&d.job_id===163926619118&&d.head==="1bb553c81dea605e3dc2f742686402beac5ced6a"&&d.attempt===1);
 ck("copy-only counters",d.proof_source_invocations===0&&d.provider_compiler_invocations===0&&d.original_endpoint_requests===0);
 ck("exact original module",d.module==="P196.OriginalForwardImage.FiniteNFA");
 ck("exact consumed source pin",d.source.git_blob==="17176b4bdfd78391adb319c1f1188b84f23479ec"&&eq(d.source,d.original_subject.source));
 ck("same original object",eq(d.object,{bytes:293552,git_blob:"f61e716a7151fae22bf64666023254f5606672d4",sha256:"8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d"}));
 ck("batch original run/head",batch.run_id===d.run_id&&batch.head===d.head&&batch.attempt===d.attempt);
 ck("batch original manifest",eq(batch.manifest,d.original_manifest));
 ck("batch original selection",eq(batch.selection,d.original_selection));
 ck("full original subject",eq(prior.build_order[0],d.original_subject));
 ck("source/module original subject",d.original_subject.module===d.module&&eq(d.original_subject.source,d.source));
 ck("batch indices",eq(batch.results.map(x=>x.index),[0,3])&&eq(batch.uninvoked.map(x=>x.index),[1,2]));
 ck("batch actual statuses",eq(batch.results.map(x=>x.status),["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"]));
 ck("batch two proof entries one type entry",batch.source_compiler_invocations===2&&batch.imported_type_audit_compiler_invocations===1);
 ck("batch no provider entries",batch.dependency_cache_compiler_invocations===0&&batch.restored_provider_compiler_invocations===0);
 ck("no fully admitted Guard5 object",eq(cache.verified_new_guard_objects,[]));
 ck("seventeen prior providers",cache.copied_dependency_count===17&&cache.restored_rows.length===17);
 ck("quarantined NFA absent from ready restored rows",!cache.restored_rows.some(x=>x.module===d.module));
 ck("inventory original identity",inv.original_run===d.run_id&&inv.original_job===d.job_id&&inv.original_head===d.head);
 ck("inventory Root verification",inv.all_decoded_byte_identities_verified===true&&inv.all_raw_blobs_published===true);
 ck("inventory exact counts",inv.files.length===238&&inv.counts.files===238&&inv.files.reduce((n,x)=>n+x.bytes,0)===1712355);
 ck("inventory all paths unique",new Set(inv.files.map(x=>x.path)).size===238);
 for(const x of inv.files)ck("fixed original inventory safe path "+x.path,!x.path.startsWith("/")&&!x.path.includes("\\")&&!x.path.split("/").some(p=>p===".."||p===""||p==="."));
 ck("Root quarantine status",r.status==="ALL_ORIGINAL_EVIDENCE_PRESERVED_NO_NEW_FULLY_QUALIFIED_ADMISSION");
 ck("Root exact authority joins",eq(r.inventory,d.inventory)&&eq(r.batch,d.batch)&&eq(r.fresh_cache,d.cache));
 ck("Root zero findings",r.counts.findings===0);
 ck("Root source object joins",eq(r.finite_nfa.source,d.source)&&eq(r.finite_nfa.object,d.object));
 const map=Object.fromEntries(inv.files.map(x=>[x.path,x]));
 const paths=["source_0/SOURCE.lean.txt","source_0/SOURCE_CONSUMED.json","source_0_public_types/AUDIT.lean.txt","source_0_public_types/AUDIT_ENTRY.json","source_0_public_types/RECEIPT.json","source_0_public_types/STDERR.txt","source_0_public_types/STDOUT.txt","source_0/FiniteNFA.olean","source_0/PROCESS_STARTED.json","source_0/QUALIFIED_RECEIPT.json","source_0/RECEIPT.json","source_0/STDERR.txt","source_0/STDOUT.txt"];
 ck("exact thirteen quarantine member paths",eq(d.evidence_members.map(x=>x.path),paths));
 ck("quarantine paths unique",new Set(d.evidence_members.map(x=>x.path)).size===13);
 const members={};
 for(const x of d.evidence_members){members[x.path]=x.pin;ck("quarantine membership "+x.path,!!map[x.path]&&eq(x.pin,{git_blob:map[x.path].git_blob,bytes:map[x.path].bytes,sha256:map[x.path].sha256}));}
 const q=J(members["source_0/QUALIFIED_RECEIPT.json"]),proof=J(members["source_0/RECEIPT.json"]),audit=J(members["source_0_public_types/RECEIPT.json"]),consumed=J(members["source_0/SOURCE_CONSUMED.json"]),started=J(members["source_0/PROCESS_STARTED.json"]),entry=J(members["source_0_public_types/AUDIT_ENTRY.json"]);
 ck("qualified receipt literal batch result",eq(q,batch.results[0]));
 ck("old rejected qualification unchanged",q.status==="IMPORT_TYPE_AUDIT_REJECTED"&&q.usable_fresh_object===false);
 ck("whole original source receipt retained",eq(q.original,proof));
 ck("whole failed imported audit retained",eq(q.imported_type_audit,audit));
 ck("actual proof PASS once",proof.status==="PASS"&&proof.exit_code===0&&proof.original_invocations===1&&proof.dependency_cache_compiler_invocations===0);
 ck("proof source exact",eq(proof.source,d.source));
 ck("proof object exact",eq(proof.candidate_object,d.object));
 ck("old imported audit exact failure",audit.status==="REJECTED"&&audit.exit_code===1&&audit.public_type_count===27&&eq(audit.source,d.old_driver));
 ck("original consumed status and no reentry",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false);
 ck("whole original consumed target",eq(consumed.target,d.original_subject));
 ck("original started source/module",eq(started.source,d.source)&&started.module===d.module);
 ck("original started counters",started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0);
 ck("original audit entry no proof/provider replay",entry.original_subject_proof_recompilations===0&&entry.accepted_provider_source_invocations===0&&entry.automatic_retry_allowed===false);
 ck("original audit limits",eq(entry.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 for(const [path,p] of [["source_0/SOURCE.lean.txt",d.source],["source_0/FiniteNFA.olean",d.object],["source_0/STDOUT.txt",proof.stdout],["source_0/STDERR.txt",proof.stderr],["source_0_public_types/AUDIT.lean.txt",d.old_driver],["source_0_public_types/STDOUT.txt",audit.stdout],["source_0_public_types/STDERR.txt",audit.stderr]])ck("exact source/stream binding "+path,Object.entries(p).every(([k,v])=>eq(members[path][k],v)));
 ck("both stderr exact empty",get(members["source_0/STDERR.txt"].git_blob)===""&&get(members["source_0_public_types/STDERR.txt"].git_blob)==="");
 ck("same seven expected proof labels",d.original_subject.audits.length===7&&eq(d.new_driver.audits,d.original_subject.audits));
 const out=get(members["source_0/STDOUT.txt"].git_blob);
 ck("source stdout no sorry axiom",!out.includes("sorryAx"));
 const parsed=[...out.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
 ck("exact original ordered audit records",eq(parsed,proof.printed_axioms)&&eq(parsed.map(x=>x.declaration),d.original_subject.audits));
 ck("proof printed audit records",proof.printed_axioms.length===7);
 ck("old driver exact",d.old_driver.git_blob==="091860e1aa869659cfb03b8b7cdd59783b39baf8"&&eq(d.old_driver,d.original_subject.public_type_audit.source));
 ck("new driver exact",d.new_driver.source.git_blob==="16f7c74f234c0d12e58848006ecef05d0499733d"&&d.new_driver.public_type_count===27);
 ck("new audit metadata unchanged except source",eq({...d.new_driver,source:d.old_driver},d.original_subject.public_type_audit));
 ck("no original artifact download",d.original_artifact_reference.download_required===false);
 for(const literal of [
 "folder.mkdir(exist_ok=False)","with dest.open(\"xb\")","f.flush();os.fsync(f.fileno())","dest.chmod(0o444)",
 "require(not dest.exists(),\"Quarantined module was not already a ready provider\")",
 "\"status\":\"QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT\",\"ready\":False",
 "d[\"new_driver\"]==m[\"quarantined_public_type_audit\"]",
 "save(folder/\"COPY_RECEIPT.json\",row);emit_cloud_files(folder)","return row",
 "audits(raw[\"source_0/STDOUT.txt\"].decode(\"utf-8\"),d[\"original_subject\"][\"audits\"])=="
 ])ck("copy helper retained boundary "+literal,src.includes(literal));
 ck("helper no native/original endpoint calls",!/\b(invoke|imported_type_audit|install_runtime|fetch|subprocess|Popen|urlopen)\s*\(/.test(src));
 ck("helper no ready promotion",!src.includes("ready.add(")&&!src.includes('"ready":True')&&!src.includes('"status":"PASS"'));
 ck("no binary read by reviewer",!P.bag[d.object.git_blob]);
 return {schema:"P196_GUARD6_QUARANTINE_INDEPENDENT_CHECKS_V1",comparisons:rows.length,failures:rows.filter(x=>!x.pass),rows,scope:"Static exact helper/descriptor/evidence joins only; final main ordering and conditional readiness remain a separate control review.",source_invocations:0,provider_invocations:0,helper_invocations:0,original_endpoint_requests:0};
});
return P=>run(P,{textPin,equal});
})()
