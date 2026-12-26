function makeStreamingDigests(){
 const K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298];
 const MAX_INPUT=64*1024*1024+64;
 const rotr=(x,n)=>(x>>>n)|(x<<(32-n)),rol=(x,n)=>(x<<n)|(x>>>(32-n));
 const need=(b,c)=>{if(!b)throw Error(c);};
 function create(kind){
  need(kind==="sha256"||kind==="sha1","DIGEST_KIND");
  return {kind,h:kind==="sha256"?[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]:[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],tail:[],total:0,finished:false};
 }
 function block(s,v,off,w){
  for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4,false);
  if(s.kind==="sha256"){
   for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))>>>0;}
   let[a,b,c,d,e,f,g,h]=s.h;
   for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
   const x=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }else{
   for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
   let[a,b,c,d,e]=s.h;
   for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}
   const x=[a,b,c,d,e];for(let i=0;i<5;i++)s.h[i]=(s.h[i]+x[i])>>>0;
  }
 }
 function update(s,data){
  need(data instanceof Uint8Array,"DIGEST_BYTES");need(!s.finished,"DIGEST_ALREADY_FINISHED");
  need(Number.isSafeInteger(s.total)&&s.total>=0&&s.total+data.length<=MAX_INPUT,"DIGEST_SIZE");
  need(Array.isArray(s.tail)&&s.tail.length<64,"DIGEST_TAIL");const w=new Uint32Array(80);let p=0;
  if(s.tail.length){const take=Math.min(64-s.tail.length,data.length);for(let i=0;i<take;i++)s.tail.push(data[i]);p=take;if(s.tail.length===64){const b=Uint8Array.from(s.tail);block(s,new DataView(b.buffer),0,w);s.tail=[];}}
  const v=new DataView(data.buffer,data.byteOffset,data.byteLength);
  while(p+64<=data.length){block(s,v,p,w);p+=64;}
  for(;p<data.length;p++)s.tail.push(data[p]);
  s.total+=data.length;return s;
 }
 function finish(s){
  need(!s.finished,"DIGEST_ALREADY_FINISHED");need(s.tail.length<64,"DIGEST_TAIL");
  const b=new Uint8Array(s.tail.length<56?64:128);b.set(s.tail);b[s.tail.length]=128;
  const v=new DataView(b.buffer);v.setUint32(b.length-8,Math.floor(s.total/0x20000000),false);v.setUint32(b.length-4,(s.total*8)>>>0,false);
  const w=new Uint32Array(80);for(let i=0;i<b.length;i+=64)block(s,v,i,w);
  s.finished=true;s.tail=[];return s.h.map(x=>x.toString(16).padStart(8,"0")).join("");
 }
 const table=new Uint32Array(256);for(let i=0;i<256;i++){let x=i;for(let k=0;k<8;k++)x=x&1?0xedb88320^(x>>>1):x>>>1;table[i]=x>>>0;}
 function crcUpdate(state,data){let c=state>>>0;for(let i=0;i<data.length;i++)c=table[(c^data[i])&255]^(c>>>8);return c>>>0;}
 function crcFinish(state){return (state^0xffffffff)>>>0;}
 function ascii(text){need([...text].every(c=>c.charCodeAt(0)<128),"NON_ASCII_PREFIX");return Uint8Array.from(text,c=>c.charCodeAt(0));}
 function gitCreate(size){need(Number.isSafeInteger(size)&&size>=0&&size<=64*1024*1024,"GIT_BLOB_SIZE");const s=create("sha1");update(s,ascii("blob "+size+"\0"));return s;}
 return {create,update,finish,crcUpdate,crcFinish,gitCreate};
}

const D=makeStreamingDigests();
function hashText(s){const bytes=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}const b=Uint8Array.from(bytes),a=D.create("sha256"),g=D.gitCreate(b.length);D.update(a,b);D.update(g,b);return{bytes:b.length,sha256:D.finish(a),git_blob:D.finish(g)};}
function reviewUnusedBinderRepair(I,H) {
  const checks=[];const C=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  function declarations(s){const m=[...s.matchAll(/^(private )?(?:theorem|def|lemma|abbrev|structure) ([A-Za-z0-9_']+)/gm)];return m.map((x,i)=>{const end=i+1<m.length?m[i+1].index:s.length,block=s.slice(x.index,end),a=block.indexOf(":=");return{name:x[2],private:!!x[1],block,header:block.slice(0,a),body:block.slice(a),raw_type:block.slice(x[0].length,a)};});}
  const a=declarations(I.before),b=declarations(I.after),by=new Map(a.map(x=>[x.name,x]));
  C("current_source_pin",JSON.stringify(H(I.after))===JSON.stringify(I.after_pin));
  C("baseline_source_pin",JSON.stringify(H(I.before))===JSON.stringify(I.before_pin));
  C("full_audit_pin",JSON.stringify(H(I.audit))===JSON.stringify(I.audit_pin));
  C("full_audit_unchanged",I.audit===I.before_audit);
  C("exact_three_byte_increase",H(I.after).bytes-H(I.before).bytes===3);
  let reconstructed=I.before;for(let i=0;i<I.patches.length;i++){const p=I.patches[i];C("forward_unique_"+i,reconstructed.split(p.before).length===2);reconstructed=reconstructed.replace(p.before,p.after);}
  C("whole_source_forward",reconstructed===I.after);
  let inverse=I.after;for(const [i,p] of [...I.patches].reverse().entries()){C("inverse_unique_"+i,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}
  C("whole_source_inverse",inverse===I.before);
  C("all_79_declarations",a.length===79&&b.length===79);
  C("declaration_order",JSON.stringify(a.map(x=>x.name))===JSON.stringify(b.map(x=>x.name)));
  const changedHeaders=[];
  for(const d of b){const old=by.get(d.name);C("unchanged_body_"+d.name,!!old&&d.body===old.body);if(d.header!==old.header)changedHeaders.push(d.name);else C("unchanged_header_"+d.name,true);}
  C("exact_two_changed_private_headers",JSON.stringify(changedHeaders)===JSON.stringify(["growing_three_second_scalar","growing_three_third_bone_scalar"]));
  for(const name of changedHeaders){const old=by.get(name),now=b.find(x=>x.name===name);C("only_unused_binder_labels_"+name,now.private&&now.header.replaceAll("(_hx :","(hx :").replaceAll("(_ha :","(ha :")===old.header);}
  const sourceTypes={},rawTypes={};for(const d of b.filter(x=>!x.private)){const fqn=I.module+"."+d.name;sourceTypes[fqn]=d.raw_type.trim();rawTypes[fqn]=d.raw_type;C("whole_public_declaration_"+d.name,d.block===by.get(d.name).block);}
  C("exact_full4_order",JSON.stringify(Object.keys(sourceTypes))===JSON.stringify(I.endpoints));
  for(const fqn of I.endpoints){C("public_trim_type_"+fqn,sourceTypes[fqn]===I.prior_review.full_public_types[fqn]);C("public_raw_type_"+fqn,rawTypes[fqn]===I.prior_review.raw_public_types[fqn]);}
  C("full_imports_preserved",JSON.stringify([...I.before.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([...I.after.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
  C("all_options_preserved",JSON.stringify([...I.before.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]))===JSON.stringify([...I.after.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
  C("source_axiom_literals_preserved",JSON.stringify([...I.after.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.prior_review.source_axiom_commands));
  C("audit_axiom_literals_preserved",JSON.stringify([...I.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.prior_review.audit_axiom_commands));
  C("all_source_prints_inside_namespace",[...I.after.matchAll(/^#print axioms /gm)].every(x=>x.index<I.after.lastIndexOf("\nend "+I.module)));
  C("prior_review_actual_pair",I.prior_review.schema==="p196-independent-source-api-review-v1"&&I.prior_review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.prior_review.reviewed_commit==="61105abfeb654867b8fc6cd70fd910a18407d771");
  C("no_math_proof_edit",a.every(x=>b.find(y=>y.name===x.name).body===x.body));
  const normalized=s=>s.replaceAll("(_hx :","(hx :").replaceAll("(_ha :","(ha :");
  C("complete_alpha_label_normalization",normalized(I.after)===normalized(I.before));
  return {schema:"p196-r134-unused-binder-incremental-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,declarations:a.length,changed_private_headers:changedHeaders,unchanged_proof_or_definition_bodies:a.length,public_source_types:sourceTypes,raw_public_source_types:rawTypes};
}
function checkSavedFailure(I,H){
 const a=JSON.parse(I.acceptance.content),f=a.stages.find(s=>s.name==="02-compile"),checks=[],C=(id,ok)=>checks.push({id,pass:!!ok});
 C("saved_diagnostic_pin",JSON.stringify(H(I.diagnostic.content))===JSON.stringify(I.diagnostic.pin));
 C("saved_acceptance_pin",JSON.stringify(H(I.acceptance.content))===JSON.stringify(I.acceptance.pin));
 C("original_identity",a.identity.run_id===51948507121&&a.identity.job_id===160614847057&&a.identity.run_attempt===1&&a.identity.head==="acb4a6cc2be6ae90b0f0d6f696cc352b62bc0bcd");
 C("saved_partial_failure",a.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&a.original_job_conclusion==="failure"&&a.full_cohort_native_acceptance===false);
 C("only_second_compile_failed",JSON.stringify(a.failed_stages)===JSON.stringify(["02-compile"])&&f.module===I.module&&f.status==="FAILED");
 C("actual_baseline_source_before_after",f.source_hashes_before[I.module]===I.before_pin.sha256&&f.source_hashes_after[I.module]===I.before_pin.sha256);
 const errors=I.diagnostic.content.trim().split("\n").map(line=>{const m=line.match(/\.lean:(\d+):(\d+): error: unused variable /);return m?{line:Number(m[1]),column:Number(m[2]),binder:line.split(String.fromCharCode(96))[1]}:null;});
 C("exact_three_measured_errors",JSON.stringify(errors)===JSON.stringify([{line:962,column:5,binder:"hx"},{line:962,column:19,binder:"ha"},{line:990,column:5,binder:"hx"}]));
 C("no_other_diagnostic_text",I.diagnostic.content.trim().split("\n").length===3);
 C("failed_object_absent",f.object_hashes_after[I.module]===null);
 C("no_timeout_or_interruption",f.returncode===1&&f.timed_out===false&&f.interrupted===false);
 C("accepted_partition_preserved",a.accepted_module_count===1&&a.accepted_endpoint_count===1&&JSON.stringify(a.partition.accepted)===JSON.stringify(["P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"]));
 C("unattempted_partition_preserved",JSON.stringify(a.partition.unattempted)===JSON.stringify(["P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint"]));
 return {checks,errors};
}
function checkAuthorDocuments(I){
 const d=JSON.parse(I.docs["SOURCE_DELTA.json"].content),a=JSON.parse(I.docs["API_BINDINGS.json"].content),p=JSON.parse(I.docs["PROVENANCE.json"].content),r=JSON.parse(I.docs["PUBLICATION_READBACK.json"].content),c=[],C=(id,ok)=>c.push({id,pass:!!ok});
 let f=I.before;for(const q of d.ordered_forward_substitutions){C("author_forward_offset_"+q.index,f.slice(q.offset,q.offset+q.before.length)===q.before);f=f.slice(0,q.offset)+q.after+f.slice(q.offset+q.before.length);}C("author_whole_forward",f===I.after);
 let b=I.after;for(const q of d.ordered_inverse_substitutions){C("author_inverse_offset_"+q.index,b.slice(q.offset,q.offset+q.before.length)===q.before);b=b.slice(0,q.offset)+q.after+b.slice(q.offset+q.before.length);}C("author_whole_inverse",b===I.before);
 C("author_three_insertions",d.source_byte_delta===3&&d.ordered_forward_substitutions.length===3);
 C("paired_api_origins",a.reviewed_commit===I.current_pair&&a.source.commit===I.current_pair&&a.audit.commit===I.current_pair);
 C("api_source_exact",a.source.path===I.current_source_path&&a.source.bytes===I.after_pin.bytes&&a.source.sha256===I.after_pin.sha256&&a.source.git_blob_sha1===I.after_pin.git_blob);
 C("api_audit_exact",a.audit.path===I.current_audit_path&&a.audit.bytes===I.audit_pin.bytes&&a.audit.sha256===I.audit_pin.sha256&&a.audit.git_blob_sha1===I.audit_pin.git_blob);
 for(const ep of I.endpoints){C("author_full_public_"+ep,a.full_public_types[ep]===I.prior_review.full_public_types[ep]);C("author_full_imported_"+ep,a.full_expanded_types[ep]===I.prior_review.full_expanded_types[ep]);}
 C("author_raw_layout_qualification",JSON.stringify(a.raw_type_equality_by_endpoint)===JSON.stringify(I.prior_review.raw_type_equality_by_endpoint));
 C("author_argument_order",JSON.stringify(a.argument_order)===JSON.stringify(I.prior_review.argument_order));
 C("saved_failure_locator",p.failure_binding.saved_diagnostic_locator.commit===I.diagnostic.commit&&p.failure_binding.saved_diagnostic_locator.path===I.diagnostic.path&&p.failure_binding.saved_diagnostic_locator.sha256===I.diagnostic.pin.sha256);
 C("source_only_status",a.native_acceptance===false&&p.native_acceptance===false&&r.native_acceptance===false);
 C("final_pair_and_docs",r.source_pair===I.current_pair&&r.documentary_commit===I.current_docs);
 C("author_readback_cardinality",r.status==="COMPLETE_EXACT_READBACK"&&r.pair_readbacks.length===2&&r.documentary_readbacks.length===8);
 return c;
}
function runReview(I){const a=reviewUnusedBinderRepair(I,hashText),b=checkSavedFailure(I,hashText),c=checkAuthorDocuments(I);const checks=[...a.checks,...b.checks,...c];return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};}
