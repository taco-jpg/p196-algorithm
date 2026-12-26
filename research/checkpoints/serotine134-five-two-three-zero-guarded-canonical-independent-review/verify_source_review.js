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


function verifyGuarded5230Composition(I){
 const checks=[],add=(group,id,ok,evidence=null)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob??a?.git_blob_sha1)===(b?.git_blob??b?.git_blob_sha1),J=r=>JSON.parse(r.content),N=s=>s.replace(/\s+/g," ").trim();
 const s=I.inputs.source.content,a=I.inputs.audit.content,module="P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroGuardedCanonicalFifth";
 const names=["actual196_five_two_three_zero_width_at_least_eight","actual196_five_two_three_zero_guarded_fifth_predecessor_profile"],ends=names.map(n=>module+"."+n);
 const api=J(I.docs["API_BINDINGS.json"]),dep=J(I.docs["DEPENDENCY_AND_REUSE_BINDINGS.json"]),ds=sourceDeclarations(s),blocks=Object.fromEntries(ds.map(d=>[d.name,d.text.trimEnd()]));
 for(const[g,rs]of Object.entries({inputs:I.inputs,docs:I.docs}))for(const[n,r]of Object.entries(rs))add("hash",g+"/"+n,pin(hashText(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),{commit:r.commit??r.ref??null,path:r.path,pin:r.pin});
 add("pins","source",pin(I.inputs.source.pin,{bytes:8847,git_blob:"8f2db0d6f100b6969a0f8b5fdbd5c228878ca40a",sha256:"77dd08184c5975236b0aa117c043eda5dc9bd6efddaba26be49a0bf9cd07abb1"}),I.inputs.source.pin);
 add("pins","audit",pin(I.inputs.audit.pin,{bytes:4466,git_blob:"f603444742ce3add8ea4d58583a1749b504c65b3",sha256:"de61b6ae67e2fc6e20a7d8d0e98b303035ff7d4e1f01b8d18edec225902ef31c"}),I.inputs.audit.pin);
 for(const role of ["source","audit"])add("origin",role,I.inputs[role].commit===I.identity.pair&&api[role].commit===I.identity.pair&&api[role].path===I.inputs[role].path&&pin(api[role],I.inputs[role].pin),api[role]);
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroIncomingProfile","P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroReturnedBitSelection","P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroGuardedFifth"];
 add("imports","exact_source",eq(imports(s),expectedImports)&&eq(imports(s),dep.direct_imports),imports(s));
 add("imports","exact_audit",eq(imports(a),[module]),imports(a));
 add("source","namespace",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"),module);
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("options",line,s.includes(line),line);
 add("source","no_holes_custom_axioms_or_linter_suppression",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b/.test(s)&&!/^#eval /m.test(s)&&!/set_option\s+linter\./.test(s),null);
 add("audit","no_holes",!/\b(sorry|admit|axiom|native_decide)\b/.test(a),null);
 add("source","one_private_two_public",ds.length===3&&ds[0].private&&ds[0].name==="one_five_ten_nine_width"&&eq(ds.filter(d=>!d.private).map(d=>d.name),names),ds.map(d=>d.name));
 add("api","endpoint_order",eq(api.endpoints,ends)&&api.module===module,ends);
 const ex=[...a.matchAll(/^example\b/gm)],fullPublic={},fullExpanded={},rawPublic={},rawExpanded={},args={},apps={};
 add("audit","two_examples",ex.length===2,ex.length);
 for(let i=0;i<2;i++){
  const n=names[i],e=ends[i],d=ds.find(d=>d.name===n),rp=d.text.slice(d.text.indexOf(n)+n.length,d.text.indexOf(":= by"));
  const begin=ex[i].index+"example".length,end=a.indexOf(":=",begin),print=a.indexOf("#print axioms",end),stop=Math.min(ex[i+1]?.index??a.length,print<0?a.length:print),ra=a.slice(begin,end),app=a.slice(end+2,stop).trim();
  rawPublic[e]=rp;rawExpanded[e]=ra;fullPublic[e]=rp.trim();fullExpanded[e]=ra.trim();args[e]=binders(rp);apps[e]=app;
  add("types",n+"_literal_raw_equal",rp===ra,{raw:hashText(rp).bytes,trim:hashText(rp.trim()).bytes});
  add("types",n+"_all_maps",rp===api.raw_public_types[e]&&ra===api.raw_expanded_types[e]&&rp.trim()===api.full_public_types[e]&&ra.trim()===api.full_expanded_types[e],hashText(rp.trim()));
  add("callers",n+"_exact",eq(args[e],api.argument_names[e])&&args[e].length===[10,17][i]&&api.argument_counts[e]===[10,17][i],args[e]);
  add("audit",n+"_application",app===e+" "+args[e].join(" "),app);
  add("axioms",n+"_commands",s.includes("#print axioms "+e)&&a.includes("#print axioms "+e)&&s.indexOf("#print axioms "+e)<s.lastIndexOf("end "+module),null);
 }
 add("types","exact_sizes",eq(ends.map(e=>hashText(fullPublic[e]).bytes),[228,3392])&&eq(ends.map(e=>hashText(rawPublic[e]).bytes),[234,3398]),null);
 add("types","literal_flags",api.expanded_audit_matches_public_types===true&&api.raw_expanded_audit_matches_public_types===true&&eq(rawPublic,rawExpanded),null);
 add("guards","time_width_frames",fullPublic[ends[0]].includes("(hk : 3 ≤ k)")&&fullPublic[ends[1]].includes("(hk : 7 ≤ k)")&&ends.every(e=>fullPublic[e].includes("(hW : 5 ≤ W)")),null);
 for(const t of ["(hdng : carry (columnSum d W) W = 0)","(hdhigh : carry (columnSum d W) (W-4) = 0)","(hnext5 : nextColumns (columnSum d W) W 4 = e+9*H)","(he : e ≤ 1)","(hHe : H ≤ e)"])add("guards",t,fullPublic[ends[1]].includes(t)&&dep.unresolved_caller_attachment.length===5,t);
 const providerBindings=[];
 for(const[role,p]of Object.entries(dep.providers)){
  const r=I.inputs["provider_"+role],pd=sourceDeclarations(r.content);
  add("provider",role+"_actual_pin",r.commit===p.commit&&r.path===p.path&&pin(r.pin,p.pin),{commit:r.commit,path:r.path,pin:r.pin});
  add("provider",role+"_unapproved_status_retained",p.status==="SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING",p.status);
  for(const b of p.public_bindings){
   const name=b.theorem.split(".").pop(),d=pd.find(d=>!d.private&&d.name===name),raw=d?.text.slice(d.text.indexOf(name)+name.length,d.text.indexOf(":="));
   add("provider",b.theorem+"_actual_full_type",!!d&&raw===b.raw_type&&raw.trim()===b.type&&eq(binders(raw),b.argument_names),{arguments:b.argument_names,pin:raw?hashText(raw):null});
   providerBindings.push({role,module:p.module,source:{commit:r.commit,path:r.path,...r.pin,git_blob_sha1:r.pin.git_blob},theorem:b.theorem,full_type:raw?.trim(),raw_type:raw,arguments:raw?binders(raw):[],source_proof_reviewed_here:false,native_acceptance:false});
  }
 }
 add("provider","four_exact_public_interfaces",providerBindings.length===4&&eq(providerBindings.map(x=>x.arguments.length),[10,10,24,15]),providerBindings.map(x=>({theorem:x.theorem,arity:x.arguments.length})));
 add("dependency","no_inferred_provider_approval",I.dependency_review_boundary.provider_source_reviews_bound===false&&I.dependency_review_boundary.provider_native_acceptance===false&&I.dependency_review_boundary.eligible_for_native_gate===false,I.dependency_review_boundary);
 add("reuse","composition_only_no_private_copies",dep.reuse.kind==="PUBLIC_API_COMPOSITION"&&dep.reuse.private_proof_body_copies===0&&dep.reuse.guarded_scalar_suppliers_reproved===false,dep.reuse);
 for(const[n,t]of Object.entries(dep.foundation.signatures))add("foundation",n,I.inputs.foundation.content.includes(t),hashText(t));
 add("foundation","source_pin",pin(dep.foundation.pin,I.inputs.foundation.pin),I.inputs.foundation.pin);
 add("core","Nat_reduceSub",I.inputs.core_nat_simprocs.content.includes("namespace Nat\n")&&I.inputs.core_nat_simprocs.content.includes("builtin_dsimproc [simp, seval] reduceSub ((_ - _ : Nat))"),{ref:I.inputs.core_nat_simprocs.ref,path:I.inputs.core_nat_simprocs.path,pin:I.inputs.core_nat_simprocs.pin});


 const need=(name,tests)=>{for(let i=0;i<tests.length;i++)add("proof_binding",name+"_"+(i+1),N(blocks[name]).includes(N(tests[i])),tests[i]);};
 need("one_five_ten_nine_width",[
  "by_cases h5 : W = 5","columnSum_symmetric q W 1 (by omega)",
  "have hi : W-1-1 = 3 := by omega","rw [hi,h1,h3] at hs",
  "by_cases h6 : W = 6","columnSum_symmetric q W 2 (by omega)",
  "have hi : W-1-2 = 3 := by omega","rw [hi,h2,h3] at hs",
  "by_cases h7 : W = 7","have hcenter : q 3 + q 3 = 9",
  "simpa only [columnSum,reflected,h7,Nat.reduceSub] using h3"
 ]);
 need(names[0],[
  "FiveTwoThreeZeroIncomingProfile.actual196_five_two_three_zero_three_predecessor_profile k W d hk hc hW h0 h1 h2 h3",
  "exact one_five_ten_nine_width q W hW hq1 hq2 hq3"
 ]);
 need(names[1],[
  "have hW8 : 8 ≤ W := actual196_five_two_three_zero_width_at_least_eight k W d (by omega) hc hW h0 h1 h2 h3",
  "FiveTwoThreeZeroReturnedBitSelection.actual196_five_two_three_zero_returned_bit_selection k W d hk hc (by omega) h0 h1 h2 h3",
  "NormalizationBridge.canonical_admissible (orbit 196 k) d W hc",
  "have hdl4 : carry (columnSum d W) 4 = 0 := by change (columnSum d W 3 + (columnSum d W 2 + (columnSum d W 1 + (columnSum d W 0 + 0) / 10) / 10) / 10) / 10 = 0 rw [h0,h1,h2,h3]",
  "FiveTwoThreeZeroGuardedFifth.three_nongrowing_guarded_fifth_columns (columnSum q W) (columnSum p W) (columnSum d W) W e H hW haq hap had hqng hpng hdng hql4 hqh4 hpl4 hph4 hdl4 hdhigh (hqp 4 (by omega)) (hpd 4 (by omega)) hnext5 he hHe",
  "have hrout4 : nextColumns (columnSum r (W-1)) (W-1) 4 = 9+H := (hrq 4 (by omega)).trans hq4",
  "have hH : H ≤ 1 := Nat.le_trans hHe he",
  "FiveTwoThreeZeroGuardedFifth.growing_predecessor_guarded_fifth_column (columnSum r (W-1)) (W-1) c delta H (by omega) har hrg hr3 hrl4 hdeltac.symm hrout4 hcb hdelta hH"
 ]);
 for(const[n,count]of [["hq1",2],["hq2",3],["hq3",4],["hql4",5],["hqh4",5],["hpl4",5],["hph4",5],["hr3",4],["hrl4",5]]){
  const line=s.split("\n").find(x=>x.includes("have "+n+" :"));
  add("list_projection",n,!!line&&(line.match(/List\.cons\.inj/g)||[]).length===count,{expected_injections:count,line});
 }
 const selection=dep.providers.selection.public_bindings[0].type,selectedConclusion=selection.slice(selection.indexOf("∃ p q r")).replace(/\be\b/g,"delta");
 const currentConclusion=fullPublic[ends[1]].slice(fullPublic[ends[1]].indexOf("∃ p q r"));
 const split=currentConclusion.indexOf("columnSum q W 4 = 9+H"),oldPart=currentConclusion.slice(0,split).replace(/\s*∧\s*$/,"");
 add("conclusion","entire_selected_history_retained",N(oldPart)===N(selectedConclusion),{comparison:"Complete imported conclusion, only existential e renamed delta."});
 const fifthFacts=["columnSum q W 4 = 9+H","columnSum p W 4 = 2*H","columnSum d W 4 = 5*H","carry (columnSum q W) (W-5) = 1","carry (columnSum p W) (W-5) = H","carry (columnSum d W) (W-5)+H = e","carry (columnSum q W) 5 = 1","carry (columnSum p W) 5 = 0","carry (columnSum d W) 5 = 0","columnSum r (W-1) 4 = 6+H+9*delta","carry (columnSum r (W-1)) 5 = delta"];
 for(const t of fifthFacts)add("conclusion",t,N(fullPublic[ends[1]]).includes(N(t)),t);
 add("conclusion","new_width_bound_both_endpoints",fullPublic[ends[0]].endsWith("8 ≤ W")&&fullPublic[ends[1]].includes("8 ≤ W ∧"),null);
 add("names","delta_not_outgoing_e",fullPublic[ends[1]].includes("∃ b c delta : Nat")&&!fullPublic[ends[1]].includes("∃ b c e : Nat")&&N(s).includes("b,c,delta,hb,hcb,hdelta,hra0,hbc,hcc,hdeltac,hrcols,hrl,hrh"),null);
 const rb=J(I.docs["PUBLICATION_READBACK.json"]);
 for(const r of rb.readbacks){
  const found=Object.values({...I.inputs,...I.docs}).find(x=>x.path===I.identity.prefix+"/"+r.path&&x.commit===r.commit);
  add("readback",r.path,!!found&&r.exact===true&&pin(r,found.pin),{commit:r.commit,path:r.path,pin:found?.pin});
 }
 const pd=I.metadata.pair_delta,dd=I.metadata.docs_delta,fd=I.metadata.final_delta,paths=x=>x.files.map(f=>f.filename).sort();
 add("publication","pair_two_source_additions",pd.too_large!==true&&pd.files.length===2&&pd.files.every(x=>x.status==="added")&&eq(paths(pd),[I.inputs.source.path,I.inputs.audit.path].sort()),paths(pd));
 add("publication","nine_doc_additions",dd.too_large!==true&&dd.files.length===9&&dd.files.every(x=>x.status==="added")&&eq(paths(dd),Object.values(I.docs).filter(x=>x.commit===I.identity.docs).map(x=>x.path).sort()),paths(dd));
 add("publication","receipt_only",fd.too_large!==true&&fd.files.length===1&&fd.files[0].filename===I.identity.prefix+"/PUBLICATION_READBACK.json"&&fd.files[0].status==="added",paths(fd));
 add("publication","ancestry_source_and_providers",I.metadata.pair_commit.sha===I.identity.pair&&I.metadata.docs_commit.parents[0].sha===I.identity.pair&&eq(I.metadata.docs_commit.parents.map(x=>x.sha),rb.ancestry_parents)&&eq(I.metadata.final_commit.parents.map(x=>x.sha),[I.identity.docs]),rb.ancestry_parents);
 const ai=J(I.docs["VERIFIER_INPUTS.json"]),ac=J(I.docs["AUTHOR_STATIC_CHECKS.json"]),cp=J(I.docs["CHECKPOINT.json"]);
 add("author","complete_source_inputs",ai.source===s&&ai.audit===a&&Object.keys(dep.providers).every(k=>ai.providers[k].source===I.inputs["provider_"+k].content),null);
 add("author","53_static_attributed_only",ac.checks_passed===53&&ac.checks_failed===0&&ac.native_execution===false&&ac.independent_review===false,{author_checks:53,not_counted_as_independent: true});
 add("status","no_new_native_claim",api.native_acceptance===false&&rb.native_acceptance===false&&cp.native_acceptance===false&&cp.genuine_review===null&&I.symbolic_assessment.native_acceptance===false,null);
 add("status","provider_and_guard_boundaries",cp.dependency_status.current_three_source_providers==="SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING"&&eq(cp.remaining_obligations,dep.unresolved_caller_attachment)&&I.symbolic_assessment.provider_proof_review_performed===false,cp.dependency_status);
 add("review","full_candidate_and_manual_assessment",I.source_complete===true&&I.symbolic_assessment.findings.length===7&&I.symbolic_assessment.findings.every(x=>x.status==="PASS")&&I.symbolic_assessment.new_scalar_census_executed===false,{findings:7,new_census:0});
 return {schema:"p196-independent-composition-source-checks-v1",checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,failures:checks.filter(x=>x.status==="FAIL"),module,endpoints:ends,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:args,explicit_argument_counts:Object.fromEntries(ends.map(e=>[e,args[e].length])),audit_applications:apps,provider_interfaces:providerBindings,declaration_bindings:ds.map(d=>({name:d.name,private:d.private,kind:d.kind,...hashText(d.text.trimEnd())})),type_pins:Object.fromEntries(ends.map(e=>[e,{raw:hashText(rawPublic[e]),full:hashText(fullPublic[e])}]))};
}
if(typeof module!=="undefined"&&module.exports)module.exports={verifyGuarded5230Composition};
