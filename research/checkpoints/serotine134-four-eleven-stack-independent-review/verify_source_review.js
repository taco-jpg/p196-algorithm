"use strict";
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

function sourceDeclarations(s){
 const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm)];
 return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.search(/^#print axioms /m);return{name:m[3],kind:m[2],private:!!m[1],start:m.index,end:end<0?s.length:end,text:s.slice(m.index,end<0?s.length:end)};});
}
function binders(type){
 let p=0,ans=[];while(p<type.length){while(p<type.length&&/\s/.test(type[p]))p++;if(type[p]!=="(")break;const start=++p;let depth=1;while(p<type.length&&depth){if(type[p]==="(")depth++;else if(type[p]===")")depth--;p++;}const g=type.slice(start,p-1);ans.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}return ans;
}


function verifyFourElevenRepair(I){
 const checks=[],add=(group,id,ok,evidence)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob??a?.git_blob_sha1)===(b?.git_blob??b?.git_blob_sha1);
 const J=r=>JSON.parse(r.content),s=I.inputs.source.content,b=I.inputs.baseline_source.content,a=I.inputs.audit.content,prior=J(I.inputs.prior_review),api=J(I.docs["API_BINDINGS.json"]),delta=J(I.docs["SOURCE_DELTA.json"]),failure=J(I.docs["FAILURE_AND_PROVENANCE.json"]),receipt=J(I.inputs.original_acceptance);
 const module="P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile",endpoint=module+".actual196_four_eleven_thirteen_affine_incoming_profile";
 for(const [group,records]of Object.entries({inputs:I.inputs,documents:I.docs}))for(const[name,r]of Object.entries(records))add("hash",group+"/"+name,pin(hashText(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),{commit:r.commit,path:r.path,pin:r.pin});
 add("baseline","genuine_review",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit===I.identity.baseline&&prior.module===module&&prior.checks_failed===0&&prior.blockers.length===0,{commit:I.inputs.prior_review.commit,passed:prior.checks_passed});
 for(const role of ["source","audit"])add("baseline",role,pin(prior[role],I.inputs["baseline_"+role].pin)&&prior[role].commit===I.inputs["baseline_"+role].commit&&prior[role].path===I.inputs["baseline_"+role].path,prior[role]);
 add("pins","current_source",I.inputs.source.pin.bytes===21421&&I.inputs.source.pin.git_blob==="a3976e5fe630417a3415289bae12d20badfd2959"&&I.inputs.source.pin.sha256==="0259b8dd50abe28f626d545deb31cd1aae5fe7ebaa495f3927e865f2289e8c71",I.inputs.source.pin);
 for(const role of ["source","audit"])add("origin",role,I.inputs[role].commit===I.identity.pair&&api[role].commit===I.identity.pair&&api[role].path===I.inputs[role].path&&pin(api[role],I.inputs[role].pin),api[role]);
 add("audit","unchanged_bytes",a===I.inputs.baseline_audit.content,I.inputs.audit.pin);
 const current=sourceDeclarations(s),old=sourceDeclarations(b),changed=["growing_four_zero_third","growing_four_zero_fourth","growing_four_one_fourth"],head=d=>d.text.slice(0,d.text.indexOf(":="));
 add("declarations","count_order",current.length===20&&eq(current.map(d=>d.name),old.map(d=>d.name)),{declarations:20});
 const bindings=[];
 for(const d of current){const o=old.find(x=>x.name===d.name),same=d.text===o.text;add("headers",d.name,head(d)===head(o),hashText(head(d)));if(!changed.includes(d.name))add("unchanged_body",d.name,same,hashText(d.text));bindings.push({name:d.name,private:d.private,kind:d.kind,header:hashText(head(d)),current:hashText(d.text),baseline:hashText(o.text),complete_declaration_unchanged:same});}
 add("delta","only_three_private_bodies",eq(current.filter(d=>d.text!==old.find(x=>x.name===d.name).text).map(d=>d.name),changed)&&current.filter(d=>changed.includes(d.name)).every(d=>d.private),changed);


 add("delta","author_frames",eq(delta.changes.map(c=>c.theorem),changed)&&delta.stack_cause_localized===false&&delta.runtime_effect==="UNMEASURED",{frames:delta.changes.length});
 let forward=b,inverse=s;
 for(const c of delta.changes){const o=old.find(d=>d.name===c.theorem),n=current.find(d=>d.name===c.theorem);add("delta",c.theorem,o.text.trimEnd()===c.before&&n.text.trimEnd()===c.after&&forward.split(c.before).length===2,c.theorem);forward=forward.replace(c.before,c.after);}
 for(const c of [...delta.changes].reverse()){if(inverse.split(c.after).length!==2)throw Error("ambiguous inverse "+c.theorem);inverse=inverse.replace(c.after,c.before);}
 add("delta","whole_forward_inverse",forward===s&&inverse===b,{source_bytes_delta:hashText(s).bytes-hashText(b).bytes});
 add("delta","exact_counts",delta.source_bytes_delta===-159&&hashText(s).bytes===hashText(b).bytes-159&&delta.unchanged_signatures===20&&delta.unchanged_complete_declarations===17&&delta.audit_changed===false,"No changes outside the three whole private frames.");
 for(const name of changed){
  const ot=old.find(d=>d.name===name).text,nt=current.find(d=>d.name===name).text,ob=ot.slice(ot.indexOf(":= by")+5),nb=nt.slice(nt.indexOf(":= by")+5);
  const op=ob.slice(0,ob.indexOf("\n    simp only")).replace(/ <;>\s*$/,""),np=nb.slice(0,nb.indexOf("\n  all_goals"));
  add("case_partition",name,op===np,{same_case_names:[...np.matchAll(/have (\w+Cases)/g)].map(m=>m[1])});
  add("proof_shape",name,!nb.includes("simp_all")&&!nb.includes("simp only")&&nb.includes("\n  all_goals\n    first\n    | omega\n"),"Explicit constructor fallback after the same bit cases.");
 }
 const third=current.find(d=>d.name===changed[0]).text,fourth=current.find(d=>d.name===changed[1]).text,last=current.find(d=>d.name===changed[2]).text;
 add("constructors","three",third.includes("| exact ⟨by omega, by omega, by omega⟩"),"All three original conjuncts.");
 add("constructors","four_and_implication",fourth.includes("| refine ⟨by omega, by omega, by omega, ?_⟩\n      intro _he0 _hg1\n      omega"),"All four original components, including both implication premises.");
 add("constructors","seven",last.includes("| exact ⟨by omega, by omega, by omega, by omega, by omega,\n        by omega, by omega⟩"),"All seven original conjuncts.");
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]),options=t=>[...t.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 add("source","imports_options",eq(imports(s),imports(b))&&eq(imports(s),["P196.Foundations.LychrelDigitSums"])&&eq(options(s),options(b)),{imports:imports(s),options:options(s)});
 add("source","no_holes_or_bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.replace(/#print axioms[^\n]*/g,""))&&!/\bby_contra\b|set_option linter/.test(s),"No new axiom, unsupported alias, linter or resource weakening.");
 const pub=current.filter(d=>!d.private),opub=old.filter(d=>!d.private),pm=s.match(/^theorem ([A-Za-z0-9_]+)\b/m),ps=pm.index+pm[0].length,pe=s.indexOf(":=",ps),em=[...a.matchAll(/^example\b/gm)],es=em[0].index+em[0][0].length,ee=a.indexOf(":=",es);
 const raw=s.slice(ps,pe),expanded=a.slice(es,ee),full=raw.trim(),expandedFull=expanded.trim(),args=binders(raw),application=a.slice(ee+2,a.indexOf("#print axioms",ee)).trim();
 add("public","one_complete_body_unchanged",pub.length===1&&pub[0].text===opub[0].text&&pm[1]==="actual196_four_eleven_thirteen_affine_incoming_profile",hashText(pub[0].text));
 add("types","literal_full_audit",em.length===1&&raw===expanded&&full===expandedFull,{raw:hashText(raw),trimmed:hashText(full)});
 add("types","prior_full_map",prior.full_public_types[endpoint]===full&&prior.full_expanded_types[endpoint]===expandedFull,{unchanged:true});
 add("types","author_maps",api.module===module&&eq(api.endpoints,[endpoint])&&api.raw_public_types[endpoint]===raw&&api.raw_expanded_types[endpoint]===expanded&&api.full_public_types[endpoint]===full&&api.full_expanded_types[endpoint]===expandedFull,api.raw_extraction_convention);


 add("callers","all_sixteen",eq(args,["k","W","b","c","e","d","hk","hcanon","hW","hb","hc","he","h0","h1","h2","h3"])&&eq(args,prior.argument_order[endpoint])&&api.argument_counts[endpoint]===16,args);
 add("audit","direct_application",application.replace(/^by\s+exact\s+/,"")===endpoint+" "+args.join(" "),application);
 for(const[label,t]of [["source",s],["audit",a]])add("axioms",label,eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint]),endpoint);
 add("axioms","source_namespace",s.indexOf("#print axioms "+endpoint)>s.indexOf("namespace "+module)&&s.indexOf("#print axioms "+endpoint)<s.indexOf("end "+module),"Existing command remains inside namespace.");
 const stage=JSON.parse(I.inputs.diagnostic.content.split("\n").find(l=>l.includes("R95_HEAD117_STAGE ")).split("R95_HEAD117_STAGE ")[1]);
 add("failure","saved_stack_abort",I.inputs.diagnostic.content.includes("Stack overflow detected. Aborting.")&&stage.returncode===-6&&stage.status==="FAILED"&&stage.name==="01-compile"&&stage.module===module,{elapsed_seconds:stage.elapsed_seconds});
 add("failure","no_localization_timeout",!/\.lean:\d+:\d+/.test(I.inputs.diagnostic.content)&&stage.timed_out===false&&stage.interrupted===false&&stage.warning_seen===false&&failure.original.line_diagnostic===null&&failure.original.cause_localization==="NOT_ESTABLISHED",failure.original);
 add("failure","all_objects_absent",Object.values(stage.object_hashes_before).every(x=>x===null)&&Object.values(stage.object_hashes_after).every(x=>x===null),"No accepted object from this attempt.");
 add("failure","baseline_failed_source",stage.source_hashes_before[module]===I.inputs.baseline_source.pin.sha256&&stage.source_hashes_after[module]===I.inputs.baseline_source.pin.sha256,"Failure belongs to eed931, not the proposed repair.");
 add("failure","receipt_identity",eq(receipt.stages,[stage])&&eq(failure.saved_stage,stage)&&receipt.identity.run_id===51954599905&&receipt.identity.job_id===160633996337&&receipt.identity.run_attempt===1&&receipt.identity.head==="0898825edfdbdc45f4d5e529acc36de4c74f6170",receipt.identity);
 add("failure","zero_acceptance_partition",receipt.accepted_module_count===0&&receipt.accepted_endpoint_count===0&&receipt.partition.accepted.length===0&&eq(receipt.partition.failed,[module])&&receipt.partition.unattempted.length===3&&receipt.checks_passed===86&&receipt.checks_failed===0,receipt.partition);
 add("failure","saved_text_pins",pin(failure.diagnostic,I.inputs.diagnostic.pin)&&pin(failure.root_receipt,I.inputs.original_acceptance.pin)&&failure.diagnostic.commit===I.identity.failure_commit,"Saved Git text only.");
 add("failure","strict_guards",stage.command.includes("-DwarningAsError=true")&&stage.command.includes("-j1")&&stage.address_space_limit_bytes===8589934592&&eq(stage.cpu_affinity,[0])&&failure.unchanged_guards.wall_cap_seconds===1200,"No resource change included in this source repair.");
 const dc=I.metadata.__docs_compare__.data,fc=I.metadata.__final_compare__.data;
 add("publication","ten_doc_additions",dc.too_large!==true&&dc.files.length===10&&dc.files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/")&&!f.filename.includes("/sources/")),dc.files.map(f=>f.filename));
 add("publication","receipt_only_final",fc.too_large!==true&&fc.files.length===1&&fc.files[0].status==="added"&&fc.files[0].filename===I.identity.prefix+"/PUBLICATION_READBACK.json",I.identity.final);
 add("publication","failure_parent",I.metadata.__pair_commit__.data.parents[0].sha===I.identity.failure_commit,I.metadata.__pair_commit__.data.parents.map(p=>p.sha));
 const rb=J(I.docs["PUBLICATION_READBACK.json"]);
 for(const r of rb.readbacks){const actual=Object.values({...I.inputs,...I.docs}).find(x=>x.commit===r.commit&&x.path===I.identity.prefix+"/"+r.path);add("publication","author_readback/"+r.path,!!actual&&r.exact===true&&pin(r,actual.pin),r);}
 const author=J(I.docs["AUTHOR_STATIC_CHECKS.json"]);
 add("provenance","author_not_native",author.checks_passed===56&&author.checks_failed===0&&author.native_execution===false&&author.independent_review===false&&author.new_scalar_census===false&&author.cause_localized===false&&author.performance_claim===false,{author_static:56,new_native_or_census:0});
 add("provenance","incremental_scope",I.assessment.new_census_executed===false&&I.assessment.native_acceptance===false&&I.assessment.cause_localized===false,{reused_genuine_review:I.inputs.prior_review.commit,manual_findings:I.assessment.findings.length});
 return{checks,checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,failures:checks.filter(c=>c.status==="FAIL"),module,endpoints:[endpoint],full_public_types:{[endpoint]:full},full_expanded_types:{[endpoint]:expandedFull},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:expanded},argument_order:{[endpoint]:args},explicit_argument_counts:{[endpoint]:args.length},audit_applications:{[endpoint]:application},type_pins:{[endpoint]:{raw:hashText(raw),full:hashText(full)}},declaration_bindings:bindings,changed_declarations:changed,stage,forward_inverse_exact:forward===s&&inverse===b};
}
if(typeof module!=="undefined"&&module.exports)module.exports={verifyFourElevenRepair};
