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


function verifyFifteenTwoSeven(I){
 const checks=[],add=(group,id,ok,evidence=null)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob??a?.git_blob_sha1)===(b?.git_blob??b?.git_blob_sha1),J=r=>JSON.parse(r.content),N=s=>s.replace(/\s+/g," ").trim();
 const s=I.inputs.source.content,a=I.inputs.audit.content,module="P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile";
 const names=["actual196_fifteen_two_seven_nongrowing_incoming_profile","actual196_fifteen_two_seven_two_predecessor_profile"],ends=names.map(n=>module+"."+n);
 const api=J(I.docs["API_BINDINGS.json"]),reuse=J(I.docs["REUSE_AND_DEPENDENCY_BINDINGS.json"]),trace=J(I.docs["PROOF_TRACE.json"]),ds=sourceDeclarations(s),blocks=Object.fromEntries(ds.map(x=>[x.name,x.text.trimEnd()]));
 for(const[g,rs]of Object.entries({inputs:I.inputs,docs:I.docs}))for(const[n,r]of Object.entries(rs))add("hash",g+"/"+n,pin(hashText(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),{commit:r.commit,path:r.path,pin:r.pin});
 add("pins","source",pin(I.inputs.source.pin,{bytes:25851,git_blob:"696ba8efca9874169f00d03e31dd47b85fd12d0b",sha256:"b636ccecab1c1216c403863376c13c34a5644dc3aa0d9b8a69e47122d059b7eb"}),I.inputs.source.pin);
 add("pins","audit",pin(I.inputs.audit.pin,{bytes:3931,git_blob:"8970fcc9d99bba5282636d5acc4e9b3ecaf3dd5e",sha256:"5926057d131133657d58b0d86503e2167b43b11cab7810622a56ce6847aa807e"}),I.inputs.audit.pin);
 for(const role of ["source","audit"])add("origin",role,I.inputs[role].commit===I.identity.pair&&api[role].commit===I.identity.pair&&api[role].path===I.inputs[role].path&&pin(api[role],I.inputs[role].pin),api[role]);
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 add("source","exact_imports",eq(imports(s),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"])&&eq(imports(s),reuse.accepted_direct_imports),imports(s));
 add("source","no_source_only_donor_import",!imports(s).some(x=>x.includes("ThreeFourFour"))&&reuse.unaccepted_module_imports.length===0,reuse.donor_status_qualification);
 add("audit","exact_import",eq(imports(a),[module]),imports(a));
 add("source","namespace",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"),module);
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("options",line,s.includes(line),line);
 add("source","no_holes_or_new_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(s)&&!/^#eval /m.test(s),"No hole, custom axiom or evaluator directive.");
 add("audit","no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(a),null);
 add("source","30_declarations",ds.length===30&&ds.filter(x=>x.private).length===28&&ds.filter(x=>x.kind==="def").length===2,{all:ds.length,private:ds.filter(x=>x.private).length});
 add("source","public_order",eq(ds.filter(x=>!x.private).map(x=>x.name),names),names);
 add("api","endpoint_order",eq(api.endpoints,ends)&&eq(api.short_endpoints,names),ends);
 const fullPublic={},fullExpanded={},rawPublic={},rawExpanded={},args={},apps={};
 const examples=[...a.matchAll(/^example\b/gm)];
 add("audit","two_examples",examples.length===2,examples.length);
 for(let i=0;i<2;i++){
  const n=names[i],e=ends[i],d=ds.find(x=>x.name===n),start=d.text.indexOf(n)+n.length,end=d.text.indexOf(":= by",start),rp=d.text.slice(start,end);
  const exStart=examples[i].index+"example".length,exEnd=a.indexOf(":=",exStart),ra=a.slice(exStart,exEnd),pr=a.indexOf("#print axioms",exEnd),app=a.slice(exEnd+2,pr<0?a.length:pr).trim();
  rawPublic[e]=rp;rawExpanded[e]=ra;fullPublic[e]=rp.trim();fullExpanded[e]=ra.trim();args[e]=binders(rp);apps[e]=app;
  add("types",n+"_raw_equal",rp===ra,{raw_bytes:hashText(rp).bytes,trim_bytes:hashText(rp.trim()).bytes});
  add("types",n+"_all_full_maps",fullPublic[e]===api.full_public_types[e]&&fullExpanded[e]===api.full_expanded_types[e],hashText(fullPublic[e]));
  add("types",n+"_all_raw_maps",rp===api.raw_public_types[e]&&ra===api.raw_expanded_types[e],hashText(rp));
  add("callers",n+"_exact_order",eq(args[e],["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"])&&args[e].length===13&&api.argument_counts[i]===13,args[e]);
  add("audit",n+"_full_application",app===e+" "+args[e].join(" "),app);
  add("axioms",n+"_source_and_audit_print",s.includes("#print axioms "+e)&&a.includes("#print axioms "+e)&&s.indexOf("#print axioms "+e)<s.lastIndexOf("end "+module),e);
 }
 add("types","exact_trimmed_sizes",hashText(fullPublic[ends[0]]).bytes===879&&hashText(fullPublic[ends[1]]).bytes===2286,{sizes:ends.map(e=>hashText(fullPublic[e]).bytes)});
 add("types","truthful_literal_flag",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(api.raw_literal_types_equal,[true,true])&&ends.every(e=>rawPublic[e]===rawExpanded[e]),true);
 add("guards","first_positive_second_three",fullPublic[ends[0]].includes("(hk : 0 < k)")&&fullPublic[ends[1]].includes("(hk : 3 ≤ k)"),null);
 add("guards","same_canonical_width_and_bits",ends.every(e=>fullPublic[e].includes("(hcanon : Canonical (orbit 196 k) d W)")&&fullPublic[e].includes("(hW : 5 ≤ W)")&&fullPublic[e].includes("(hab : a ≤ 1) (hcb : c ≤ 1)")),null);
 const donorBlocks=Object.fromEntries(sourceDeclarations(I.inputs.donor_three_four_four.content).map(d=>[d.name,d.text.trimEnd()])),reuseBindings=[];
 add("reuse","eleven_count",reuse.exact_private_donors.length===11&&reuse.private_reuse_count===11&&reuse.new_private_declarations===17,reuse.exact_private_donors.map(x=>x.name));
 for(const r of reuse.exact_private_donors){
  const match=blocks[r.name]===donorBlocks[r.name]&&blocks[r.name]===r.full_text;
  add("reuse",r.name,match&&pin(hashText(r.full_text),r)&&pin(r.immediate_origin,I.inputs.donor_three_four_four.pin)&&r.immediate_origin.commit===I.inputs.donor_three_four_four.commit,{name:r.name,pin:hashText(blocks[r.name]),origin:r.immediate_origin});
  reuseBindings.push({name:r.name,exact_body_equal:match,body_pin:hashText(blocks[r.name]),origin:r.immediate_origin});
 }
 const prior=J(I.inputs.donor_peer);
 add("reuse","genuine_prior_review",pin(reuse.immediate_donor_source_review,I.inputs.donor_peer.pin)&&prior.reviewed_commit===I.inputs.donor_three_four_four.commit&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.native_acceptance===false&&prior.checks_failed===0,{commit:I.inputs.donor_peer.commit,checks_reused:prior.checks_passed,prior_native:false});
 const gd=sourceDeclarations(I.inputs.global.content).find(x=>x.name==="actual196_outer_one_tail");
 const graw=gd.text.slice(gd.text.indexOf(gd.name)+gd.name.length,gd.text.indexOf(":= by")).trim();
 add("dependency","Global_full_public_type",graw===reuse.accepted_global.full_used_type&&pin(reuse.accepted_global.source,I.inputs.global.pin),hashText(graw));
 add("dependency","Foundation_exact",pin(reuse.foundation.source,I.inputs.foundation.pin),I.inputs.foundation.pin);
 for(const f of I.foundation_api)for(const q of f.signatures)add("foundation_api",f.fqn,I.inputs.foundation.content.includes(q.text)&&pin(hashText(q.text),q.pin),q.pin);


 const need=(name,tests)=>{for(let i=0;i<tests.length;i++){const t=tests[i];add("source_binding",name+"_"+(i+1),N(blocks[name]).includes(N(t)),t);}};
 need("growing_outer_at_most_ten",["have he := next_column_overflow_outer p L ha.1 hg","have ht : carry p 1 = p 0 / 10 := by simp only [carry, Nat.add_zero]"]);
 need("incoming_fifteen_two_seven",[
  "have hcap := growing_outer_at_most_ten p L ha hg",
  "ng_cell p L 0 0 0 15 ha (by omega) hng hl0 hh0 h0",
  "ng_cell p L 1 0 1 (2+9*a) ha (by omega) hng hl1 hh1 h1",
  "ng_cell p L 2 1 a (7+9*c) ha (by omega) hng hl2 hh2 h2",
  "[carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,a]",
  "[carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,a,c]"
 ]);
 need("actual_three_large_second_impossible",[
  "actual_predecessor k W d hk hcanon hW",
  "(k-1) u L hprev hp0",
  "have hcap := hglobal.1",
  "ng_cell (columnSum u L) L 1 0 1 (15+2*a) hu (by omega) hng hl1 hh1 hout1",
  "growing_head_three _ _ _",
  "growing_three_large_second_impossible (columnSum u L 1) (carry (columnSum u L) (L-1)) a hh1 he1.symm"
 ]);
 need("actual_seven_large_second_grows",[
  "(hk : 2 ≤ k)","actual_predecessor k W d (by omega) hcanon hW",
  "ng_cell (columnSum u L) L 1 0 1 (11+4*a) hu (by omega) hng hl1 hh1 hout1",
  "have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hwidth",
  "actual_three_large_second_impossible (k-1) W a u (by omega) hprev hW hab hp0 hp1",
  "carry (columnSum u L) L = 1"
 ]);
 need("growing_seven_second",[
  "(_hlo : l = (x+1)/10) (_hhi : b = (x+e)/10)",
  "x = 4+4*a+9*b ∧ l = b",
  "rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases he' with rfl | rfl"
 ]);
 need("growing_seven_third",[
  "(_hlo : l = (x+b)/10) (_hhi : e = (x+h)/10)",
  "(a = 0 ∧ c = 0 ∧ b = 1 ∧ l = 1 ∧ e = 0 ∧ h = 0 ∧ x = 9)",
  "(a = 0 ∧ c = 1 ∧ l = e ∧ x = 3+9*l)",
  "(a = 1 ∧ c = 0 ∧ l = e ∧ x = 5+9*l)",
  "(a = 1 ∧ c = 1 ∧ l = e ∧ x = 9+9*l ∧ b ≤ l ∧ h ≤ l)"
 ]);
 add("source_binding","corner_decide_closed",N(blocks.growing_seven_third_nine_corner).endsWith("1 = (9+1)/10 ∧ 0 = (9+0)/10 ∧ (9+1)%10 + (4+4*0+9*1+0)%10 = 3+10*0+4*0 := by decide"),"Closed corner only; no execution by this review.");
 need("growing_seven_affine_profile",[
  "growing_head_seven _ _ _ (growing_head p L 7 ha hg h0)",
  "carry p (L-1) = (p 1 + carry p (L-2))/10",
  "carry p 3 = (p 2 + carry p 2)/10",
  "carry p (L-2) = (p 2 + carry p (L-3))/10",
  "growing_seven_third (p 2) (carry p (L-1)) (carry p 3) (carry p (L-2)) (carry p (L-3)) a c",
  "⟨carry p (L-1),carry p 3,carry p (L-2),carry p (L-3)"
 ]);
 need("actual_seven_affine_growing_profile",[
  "actual_seven_large_second_grows k W a d hk hcanon hW hab h0 h1",
  "have hLW : L+1 = W",
  "growing_seven_affine_profile (columnSum u L) L a c hu hL hab hcb hg",
  "((hcols 0 (by omega)).trans h0) ((hcols 1 (by omega)).trans h1) ((hcols 2 (by omega)).trans h2)"
 ]);
 need("fifteen_two_seven_own_cuts",[
  "carry p 1 = 1", "carry p 2 = a", "carry p 3 = c",
  "carry p (W-2) = c", "carry p (W-1) = a", "carry p W = 1",
  "⟨carry p (W-3),hh3b,hg"
 ]);
 need(names[0],[
  "actual_predecessor k W d hk hcanon hW",
  "incoming_fifteen_two_seven (columnSum t L) L a c ht hL hab hcb",
  "simpa only [nextWidth,if_pos hng] using hwidth",
  "exact ⟨t,hprev,ht,hwidth,hcols,hng,hp0,hp1,hp2,hl,hh⟩"
 ]);
 need(names[1],[
  "fifteen_two_seven_own_cuts (columnSum d W) W a c hd (by omega) hab hcb h0 h1 h2",
  "actual196_fifteen_two_seven_nongrowing_incoming_profile k W a c d (by omega) hcanon hW hab hcb h0 h1 h2",
  "actual_seven_affine_growing_profile (k-1) W a c t (by omega) hprevT hW hab hcb hT0 hT1 hT2",
  "have htime : k-1-1 = k-2 := by omega",
  "rw [htime] at hprevU"
 ]);
 for(const[e,terms]of [[ends[0],["Canonical (orbit 196 (k-1)) t W","nextColumns (columnSum t W) W i = columnSum d W i","= [0,0,1,a]","= [0,1,a,c]"]],[ends[1],["Canonical (orbit 196 (k-2)) u L","4 ≤ L","L+1 = W","nextColumns (columnSum u L) L i = columnSum t W i","= [0,1,a,c]","= [1,a,c,s]","= [0,1,b,l]","= [1,b,e,h]"]]]){
  for(let i=0;i<terms.length;i++)add("public_conclusion",e+"_"+i,N(fullPublic[e]).includes(N(terms[i])),terms[i]);
 }
 add("public_conclusion","no_width_five_for_second_parent",!N(fullPublic[ends[1]]).includes("5 ≤ L")&&trace.surviving_second_predecessor.lower_width_bound==="4 <= L",null);
 add("dependency","same_Global_only_first_conjunct",blocks.actual_three_large_second_impossible.includes("have hcap := hglobal.1")&&(s.match(/Actual196OuterOneGlobal\.actual196_outer_one_tail/g)||[]).length===1,reuse.accepted_global.used_conjunct);


 const rb=J(I.docs["PUBLICATION_READBACK.json"]);
 for(const r of rb.complete_readbacks){
  const found=Object.values({...I.inputs,...I.docs}).find(x=>x.path===r.path&&x.commit===r.commit);
  add("author_readback_binding",r.path,!!found&&r.full_readback===true&&pin(r,found.pin),{commit:r.commit,path:r.path,pin:found?.pin});
 }
 const manifest=J(I.docs["INPUT_MANIFEST.json"]);
 add("manifest","paired_files",manifest.source_pair===I.identity.pair&&manifest.source_files.length===2&&manifest.source_files.every(r=>Object.values(I.inputs).some(x=>x.path===r.path&&x.commit===r.commit&&pin(r,x.pin))),manifest.source_files.map(x=>x.path));
 add("manifest","all_named_docs",manifest.documents.length===13&&manifest.documents.every(r=>Object.values(I.docs).some(x=>x.path===r.path&&pin(r,x.pin))),manifest.documents.map(x=>x.path));
 const paths=x=>x.files.map(f=>f.filename).sort(),pd=I.metadata.pair_delta,dd=I.metadata.docs_delta,fd=I.metadata.final_delta;
 add("publication","pair_commit_and_parent",I.metadata.pair_commit.sha===I.identity.pair&&eq(I.metadata.pair_commit.parents.map(x=>x.sha),["7d747d05730fb7b433105a8110546f0caf8fb337"]),I.metadata.pair_commit.tree.sha);
 add("publication","pair_two_source_additions",pd.too_large!==true&&pd.files.length===2&&pd.files.every(f=>f.status==="added")&&eq(paths(pd),[I.inputs.source.path,I.inputs.audit.path].sort()),paths(pd));
 add("publication","fourteen_document_additions",dd.too_large!==true&&dd.files.length===14&&dd.files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/")&&!f.filename.includes("/sources/"))&&eq(paths(dd),Object.values(I.docs).filter(r=>r.commit===I.identity.docs).map(r=>r.path).sort()),paths(dd));
 add("publication","receipt_only_final",fd.too_large!==true&&fd.files.length===1&&fd.files[0].status==="added"&&fd.files[0].filename===I.identity.prefix+"/PUBLICATION_READBACK.json",paths(fd));
 add("publication","document_and_final_ancestry",eq(I.metadata.docs_commit.parents.map(x=>x.sha),[I.identity.pair])&&eq(I.metadata.final_commit.parents.map(x=>x.sha),[I.identity.docs])&&rb.source_pair===I.identity.pair&&rb.documentary_commit===I.identity.docs&&rb.source_tree===I.metadata.pair_commit.tree.sha&&rb.documentary_tree===I.metadata.docs_commit.tree.sha,null);
 const author=J(I.docs["AUTHOR_CHECKS.json"]),scalar=J(I.docs["SCALAR_DIAGNOSTICS.json"]),ain=J(I.docs["VERIFIER_INPUTS.json"]),prov=J(I.docs["PROVENANCE.json"]),cp=J(I.docs["CHECKPOINT.json"]);
 add("author","saved_actual_inputs_match",ain.source===s&&ain.audit===a&&eq(ain.names,names)&&eq(ain.full_types,fullPublic)&&reuse.exact_private_donors.every(r=>ain.donor_blocks[r.name]===blocks[r.name]),null);
 add("author","56_static_checks_attributed",author.passed===56&&author.failed===0&&author.checks.length===56&&author.checks.every(x=>x.pass===true)&&author.native_acceptance===false,{executed_by_author:56,not_counted_as_independent_checks:true});
 add("author","scalar_diagnostic_not_repeated",scalar.checks===2888&&scalar.antecedents===48&&scalar.failed===0&&scalar.results.every(x=>x.failures.length===0)&&I.symbolic_assessment.new_census_executed===false,{author_assignments:2888,independent_reexecutions:0});
 add("author","auxiliary_scalar_not_claimed_as_source_lemma",scalar.results.some(x=>x.name==="ng_seven_third")&&!blocks.ng_seven_third&&prov.scalar_only_checks.scope.includes("not needed"),prov.scalar_only_checks.scope);
 add("author","prior_assistance_distinguished",prov.symbolic_assistance.source_api_review===false&&prov.symbolic_assistance.native===false&&I.prior_assistance.source_approval===false,I.prior_assistance);
 add("status","candidate_native_pending",api.native_acceptance===false&&cp.native_acceptance===false&&rb.native_acceptance===false&&reuse.native_acceptance===false&&I.symbolic_assessment.native_acceptance===false,null);
 add("review","whole_source_and_manual_assessment",I.source_complete===true&&I.symbolic_assessment.source_pair===I.identity.pair&&I.symbolic_assessment.findings.length===8&&I.symbolic_assessment.findings.every(x=>x.status==="PASS"),{findings:8,symbolic_derivations:I.symbolic_assessment.scalar_derivations.length});
 return {schema:"p196-independent-static-source-checks-v1",checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,failures:checks.filter(x=>x.status==="FAIL"),module,endpoints:ends,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:args,explicit_argument_counts:Object.fromEntries(ends.map(e=>[e,args[e].length])),audit_applications:apps,reuse_bindings:reuseBindings,declaration_bindings:ds.map(d=>({name:d.name,kind:d.kind,private:d.private,...hashText(d.text.trimEnd())})),type_pins:Object.fromEntries(ends.map(e=>[e,{raw:hashText(rawPublic[e]),full:hashText(fullPublic[e])}]))};
}
if(typeof module!=="undefined"&&module.exports)module.exports={verifyFifteenTwoSeven};
