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


function verifyFifteenRepair(R){
 const checks=[],C=(id,yes,evidence={})=>checks.push({id,status:yes?"PASS":"FAIL",evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const src=R.inputs.source.content,old=R.inputs.baseline_source.content,audit=R.inputs.audit.content;
 const sig=d=>d.text.slice(d.text.indexOf(d.name)+d.name.length,d.text.indexOf(":="));
 const header=d=>d.text.slice(0,d.text.indexOf(":=")),body=d=>d.text.slice(d.text.indexOf(":=")+2);
 const ds=sourceDeclarations(src),os=sourceDeclarations(old),pub=ds.filter(d=>!d.private&&d.kind==="theorem");
 const module="P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile",names=pub.map(d=>module+"."+d.name);
 for(const [n,x] of Object.entries(R.inputs)){const p=hashText(x.content);C("input_hash_"+n,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===x.pin.git_blob&&(!x.reported_git||p.git_blob===x.reported_git),{commit:x.commit,path:x.path,pin:p});}
 for(const [n,x] of Object.entries(R.docs)){const p=hashText(x.content);C("document_hash_"+n,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===x.pin.git_blob&&p.git_blob===x.reported_git&&p.git_blob===x.directory_git,{path:x.path,pin:p});}
 C("current_source_exact_pin",R.inputs.source.pin.bytes===25850&&R.inputs.source.pin.git_blob==="a5a00b52b13676636de7d9d6f108fba9889916ec"&&R.inputs.source.pin.sha256==="6508057d9ae5d3b8017c181c7041bf51fb64cf48ff0135c8ebbc4839e6683da0");
 C("current_pair_both_roles",R.identity.pair==="8fb88f747a4bf410c1f0dc29b24518f99759225d"&&R.inputs.source.commit===R.identity.pair&&R.inputs.audit.commit===R.identity.pair);
 C("baseline_source_pair",R.inputs.baseline_source.commit==="5d1d1d2bf47313444ffbf8231afe6ccaf0d0cd2b"&&R.inputs.baseline_source.pin.git_blob==="696ba8efca9874169f00d03e31dd47b85fd12d0b");
 const delta=JSON.parse(R.docs["SOURCE_DELTA.json"].content),oldLine="    simpa only [carry,h0,Nat.add_zero]\n",newLine="    simp only [carry,h0,Nat.add_zero]\n";
 C("exact_recorded_single_line",delta.old_line===oldLine&&delta.new_line===newLine&&delta.byte_delta===-1&&delta.changed_private_theorem==="fifteen_two_seven_own_cuts");
 C("unique_before_and_after_lines",old.split(oldLine).length===2&&src.split(newLine).length===2);
 C("whole_forward_exact",old.replace(oldLine,newLine)===src);
 C("whole_inverse_exact",src.replace(newLine,oldLine)===old);
 C("one_byte_removed",hashText(src).bytes===hashText(old).bytes-1);
 C("same30_declaration_names",ds.length===30&&eq(ds.map(x=>[x.private,x.kind,x.name]),os.map(x=>[x.private,x.kind,x.name])));
 C("all30_headers_exact",ds.every((d,i)=>header(d)===header(os[i])));
 const changed=ds.filter((d,i)=>d.text!==os[i].text).map(x=>x.name);
 C("only_target_private_body_changed",eq(changed,["fifteen_two_seven_own_cuts"])&&ds.find(d=>d.name===changed[0]).private===true);
 C("other29_complete_declarations_exact",ds.filter((d,i)=>d.text===os[i].text).length===29);
 C("both_public_bodies_exact",pub.length===2&&pub.every(d=>body(d)===body(os.find(x=>x.name===d.name))));
 C("audit_all_bytes_exact",audit===R.inputs.baseline_audit.content&&hashText(audit).bytes===3931&&hashText(audit).git_blob==="8970fcc9d99bba5282636d5acc4e9b3ecaf3dd5e");
 const target=ds.find(d=>d.name==="fifteen_two_seven_own_cuts");
 C("carry_goal_and_only_list_unchanged",target.text.includes("have hl1 : carry p 1 = 1 := by\n"+newLine)&&sig(target).includes("(h0 : p 0 = 15)"));
 C("measured_line471_fixed",src.split("\n")[470]==="    simp only [carry,h0,Nat.add_zero]"&&old.split("\n")[470]==="    simpa only [carry,h0,Nat.add_zero]");
 const imports=[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),options=[...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 C("imports_exact_to_baseline",eq(imports,[...old.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));
 C("options_exact_to_baseline",eq(options,[...old.matchAll(/^set_option (.+)$/gm)].map(m=>m[1])));
 C("namespace_preserved",src.includes("namespace "+module+"\n")&&src.trim().endsWith("end "+module));
 const prints=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),aprints=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 C("full2_prints_preserved",eq(prints,names)&&eq(aprints,names));
 C("source_prints_inside_namespace",src.lastIndexOf("#print axioms ")<src.lastIndexOf("end "+module));
 const prior=JSON.parse(R.inputs.prior_review.content),api=JSON.parse(R.docs["FULL_API.json"].content);
 C("genuine_prior_math_review",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit===R.inputs.baseline_source.commit&&prior.checks_failed===0&&prior.blockers.length===0);
 C("prior_source_hash_matches",prior.source.git_blob===R.inputs.baseline_source.pin.git_blob&&prior.source.sha256===R.inputs.baseline_source.pin.sha256&&prior.audit.git_blob===R.inputs.audit.pin.git_blob);
 C("current_api_pair",api.source_pair===R.identity.pair&&api.module===module&&eq(api.endpoints,names));
 const examples=[...audit.matchAll(/^example\b/gm)],full={},expanded={},raws={},araws={},orders={},pins={},applications={};
 C("full2_audit_examples",examples.length===2);
 for(let i=0;i<pub.length;i++){
  const d=pub[i],n=names[i],raw=sig(d),start=examples[i].index;
  const next=examples[i+1]?.index??audit.length,pc=audit.indexOf("#print axioms",start),end=pc>=0?Math.min(pc,next):next,txt=audit.slice(start,end);
  const ar=txt.slice("example".length,txt.indexOf(":=")),app=txt.slice(txt.indexOf(":=")+2).trim(),args=binders(raw);
  full[n]=raw.trim();expanded[n]=ar.trim();raws[n]=raw;araws[n]=ar;orders[n]=args;applications[n]=args.join(" ");pins[n]={raw:hashText(raw),trimmed:hashText(raw.trim()),audit_raw:hashText(ar)};
  C("literal_public_audit_type_"+i,raw===ar&&raw===sig(os.find(x=>x.name===d.name)));
  C("all13_callers_"+i,args.length===13&&eq(args,prior.argument_order[n]));
  C("direct_audit_term_"+i,app===n+" "+args.join(" "));
  C("prior_full_type_unchanged_"+i,prior.full_public_types[n]===raw.trim()&&prior.full_expanded_types[n]===ar.trim());
  C("current_full_api_exact_"+i,api.full_public_types[n]===raw.trim()&&api.full_expanded_types[n]===ar.trim()&&api.raw_public_types[n]===raw&&api.raw_expanded_types[n]===ar);
 }


 const saved=JSON.parse(R.inputs.saved_acceptance.content),stage=saved.stages.find(x=>x.name==="03-compile"),diagnostic=R.docs["ORIGINAL_DIAGNOSTIC.txt"].content;
 C("saved_original_identity",saved.identity.run_id===51961438920&&saved.identity.job_id===160655405263&&saved.identity.run_attempt===1);
 C("failed_target_same_baseline_source",stage.module===module&&stage.status==="FAILED"&&stage.returncode===1&&stage.source_hashes_before[module]===R.inputs.baseline_source.pin.sha256);
 C("failed_target_has_no_accepted_object",stage.object_hashes_after[module]===null&&!saved.accepted.some(x=>x.module===module));
 C("actual_partition_preserved",saved.accepted_module_count===2&&saved.accepted_endpoint_count===4&&eq(saved.partition.failed,[module])&&eq(saved.partition.unattempted,["P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction"]));
 C("exact_diagnostic_copy",diagnostic===delta.original_evidence.diagnostic&&diagnostic.includes("FifteenTwoSevenAffineIncomingProfile.lean:471:4: error: try 'simp' instead of 'simpa'"));
 C("diagnostic_saved_origin",delta.original_evidence.commit===R.inputs.saved_acceptance.commit&&delta.original_evidence.path===R.inputs.saved_acceptance.path&&delta.original_evidence.run===51961438920&&delta.original_evidence.job===160655405263);
 C("standard_axiom_diagnostic_not_acceptance",saved.failed_stage_axiom_diagnostics.length===1&&saved.failed_stage_axiom_diagnostics[0].stage==="03-compile"&&saved.failed_stage_axiom_diagnostics[0].accepted===false&&saved.failed_stage_axiom_diagnostics[0].contains_unapproved_axioms===false);
 const author=JSON.parse(R.docs["AUTHOR_REVIEW.json"].content);C("author87_checks_attributed_only",author.checks_passed===87&&author.checks_failed===0&&author.native_acceptance===false);
 const correction=JSON.parse(R.docs["CHECKER_CORRECTION.json"].content);C("author_checker_correction_separate",correction.prior_checks_failed===4&&correction.reason.includes("direct proof terms")&&correction.reason.includes("Candidate source and audit unchanged"));
 const rb=JSON.parse(R.docs["PUBLICATION_READBACK.json"].content);C("author_readbacks12_plus_receipt13",rb.complete_readback_count===12&&rb.source_readbacks.length===2&&rb.documentation_readbacks.length===10&&Object.keys(R.docs).length+2===13);
 const comparison=R.metadata.author_pair_to_final;C("pair_to_final_only_docs",comparison.too_large!==true&&comparison.files.every(x=>x.status==="added")&&eq(comparison.files.map(x=>x.filename).sort(),Object.keys(R.docs).map(n=>R.identity.prefix+"/"+n).sort()));
 const declarations=ds.map((d,i)=>({name:d.name,private:d.private,kind:d.kind,header_pin:hashText(header(d)),whole_pin:hashText(d.text),prior_whole_pin:hashText(os[i].text),whole_unchanged:d.text===os[i].text,header_unchanged:header(d)===header(os[i])}));
 return{schema:"p196-r134-fifteen-linter-repair-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,module,endpoints:names,imports,options,full_public_types:full,full_expanded_types:expanded,raw_public_types:raws,raw_expanded_types:araws,argument_order:orders,audit_applications:applications,type_pins:pins,source_axiom_commands:prints,audit_axiom_commands:aprints,declaration_bindings:declarations,changed_declarations:changed,exact_delta:{old_line:oldLine,new_line:newLine,forward:old.replace(oldLine,newLine)===src,inverse:src.replace(newLine,oldLine)===old,byte_delta:-1},native_executions:0,original_requests:0,new_scalar_enumerations:0};
}
