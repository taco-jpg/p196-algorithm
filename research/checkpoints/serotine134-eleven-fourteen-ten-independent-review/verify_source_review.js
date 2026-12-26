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


function verifyElevenFourteenTen(R){
 const checks=[];const C=(id,condition,evidence={})=>checks.push({id,status:condition?"PASS":"FAIL",evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const sig=d=>d.text.slice(d.text.indexOf(d.name)+d.name.length,d.text.indexOf(":="));
 const proof=d=>d.text.slice(d.text.indexOf(":=")+2).trim();
 const src=R.inputs.source.content,audit=R.inputs.audit.content,decl=sourceDeclarations(src),old=sourceDeclarations(R.inputs.donor_source.content);
 const ns="P196.Actual196NongrowthAdjacency.ElevenFourteenTenIncomingObstruction",name="actual196_eleven_fourteen_ten_impossible",fqn=ns+"."+name;
 const expectedPins={
 source:{bytes:11918,git_blob:"54b27ce2ffec5fc3ca74131f83dba4df347a6670",sha256:"c3b712d1f73a6d0d2fdb61bf406a13c627fc82e5ee7262391e3c773b1d2ee7a7"},
 audit:{bytes:734,git_blob:"48036ab9a262a87eb565e6f06f0e9786e2694448",sha256:"353f601c00cefbc7d88e80af5adbf20c32086a615617b2d925f94be7f70e1060"},
 donor_source:{bytes:11987,git_blob:"b990a4e82ac0b2c5c80307dcd2121191e98a10a0",sha256:"0007df3099c81e8f437e4f73493b5791e362b8b35c4b8cb9750baf9b3654e3f3"},
 donor_review:{bytes:30953,git_blob:"222371d6aff3cc8078218a39183b0c3354bca9f4",sha256:"9bf423007c6a6db9901bdc6f8f7ad3b9bf2fc182afeabfc9a1f23aac3a9e85ef"}
 };
 for(const [role,x] of Object.entries(R.inputs)){const h=hashText(x.content);C("full_read_hash_"+role,h.bytes===x.pin.bytes&&h.sha256===x.pin.sha256&&h.git_blob===x.pin.git_blob&&(!x.reported_git||x.reported_git===h.git_blob),{commit:x.commit,path:x.path,pin:h});if(expectedPins[role])C("independent_expected_pin_"+role,["bytes","git_blob","sha256"].every(k=>h[k]===expectedPins[role][k]));}
 for(const [name,x] of Object.entries(R.docs)){const h=hashText(x.content);C("author_doc_hash_"+name,h.bytes===x.pin.bytes&&h.sha256===x.pin.sha256&&h.git_blob===x.pin.git_blob&&(!x.reported_git||x.reported_git===h.git_blob)&&(!x.directory_git||x.directory_git===h.git_blob),{path:x.path,pin:h});}
 C("exact_paired_origin",R.inputs.source.commit==="83ca9b75fad78fb443650a23abad5a2fdb0c8654"&&R.inputs.audit.commit===R.inputs.source.commit&&R.identity.pair===R.inputs.source.commit);
 const imports=[...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);C("direct_imports_foundation_global_only",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 C("audit_only_new_module",eq([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[ns]));
 const options=[...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);C("fixed_options",eq(options,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));C("audit_same_options",eq([...audit.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),options));
 C("exact_namespace",src.includes("namespace "+ns+"\n")&&src.trim().endsWith("end "+ns));
 const pub=decl.filter(d=>!d.private&&d.kind==="theorem");C("one_public_endpoint",pub.length===1&&pub[0].name===name);
 C("all_declaration_scope",decl.length===21&&decl.filter(d=>d.private).length===20);
 const sourcePrints=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),auditPrints=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);C("source_axiom_full1",eq(sourcePrints,[fqn]));C("audit_axiom_full1",eq(auditPrints,[fqn]));C("print_inside_namespace",src.lastIndexOf("#print axioms ")<src.lastIndexOf("end "+ns));
 const code=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");C("no_proof_holes_or_axiom_injection",!(/\b(sorry|admit|sorryAx|native_decide|unsafe)\b/.test(code))&&!/^(axiom|constant|opaque)\s/m.test(code));
 const raw=sig(pub[0]),ex=audit.slice(audit.indexOf("\nexample")+1,audit.indexOf("\n#print axioms"));const auditRaw=ex.slice("example".length,ex.indexOf(":=")),application=ex.slice(ex.indexOf(":=")+2).trim(),args=binders(raw);
 C("single_audit_example",[...audit.matchAll(/^example\b/gm)].length===1);
 C("literal_raw_full_type_match",raw===auditRaw,{raw:hashText(raw),trimmed:hashText(raw.trim())});
 C("all_nine_callers",eq(args,["k","W","d","hk","hc","hW","h0","h1","h2"]));
 C("direct_full_audit_application",norm(application)==="by exact "+fqn+" "+args.join(" "));
 C("exact_actual_time_guard",raw.includes("(hk : 3 ≤ k)"));
 C("exact_canonical_witness",raw.includes("(hc : Canonical (orbit 196 k) d W)"));
 C("caller_width_four_retained",raw.includes("(hW : 4 ≤ W)")&&!raw.includes("(hW : 5 ≤ W)"));
 C("literal_target_prefix",raw.includes("(h0 : columnSum d W 0 = 11)")&&raw.includes("(h1 : columnSum d W 1 = 14)")&&raw.includes("(h2 : columnSum d W 2 = 10) : False"));
 const reused=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","ng_0_0_2","growing_head_small","ng_eleven_head","ng_fourteen_second","ng_five_head","ng_seventeen_second","ng_eighteen_second","growing_small_second_bound"];
 const reuse=[];
 for(const n of reused){const a=decl.find(d=>d.name===n),b=old.find(d=>d.name===n);C("literal_donor_"+n,!!a&&!!b&&a.text===b.text);reuse.push({name:n,donor_commit:R.inputs.donor_source.commit,donor_path:R.inputs.donor_source.path,pin:hashText(a.text)});}
 const newNames=decl.filter(d=>!reused.includes(d.name)).map(d=>d.name);
 C("exact_six_new_declarations",eq(newNames,["ng_ten_after_one_zero","ng_four_after_ones","admissible_eleven_fourteen_ten_predecessor","admissible_five_seventeen_four_predecessor","admissible_two_eighteen_eleven_predecessor",name]));
 const donorReview=JSON.parse(R.inputs.donor_review.content);C("genuine_donor_review",donorReview.schema==="p196-independent-source-api-review-v1"&&donorReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorReview.reviewed_commit===R.inputs.donor_source.commit&&donorReview.source.git_blob===R.inputs.donor_source.pin.git_blob&&donorReview.checks_failed===0&&donorReview.blockers.length===0);


 const get=n=>decl.find(d=>d.name===n),n1=get("ng_ten_after_one_zero"),n2=get("ng_four_after_ones");
 C("new_scalar_one_exact_statement",norm(sig(n1))==="(x a b : Nat) (h : NgCell x 1 0 10 a b) : x = 4 ∧ a = 0 ∧ b = 1");
 C("new_scalar_two_exact_statement",norm(sig(n2))==="(x a b : Nat) (h : NgCell x 1 1 4 a b) : x = 11 ∧ a = 1 ∧ b = 1");
 for(const d of [n1,n2])C("complete_new_scalar_predicate_"+d.name,norm(proof(d))==="by rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩ exact ⟨by omega,by omega,by omega⟩");
 const p1=get("admissible_eleven_fourteen_ten_predecessor"),p2=get("admissible_five_seventeen_four_predecessor"),p3=get("admissible_two_eighteen_eleven_predecessor");
 for(const [d,ys,xs] of [[p1,[11,14,10],[5,17,4]],[p2,[5,17,4],[2,18,11]],[p3,[2,18,11],[1,9,5]]]){
  const t=norm(sig(d)),b=norm(proof(d));
  C("profile_guard_"+d.name,t.includes("(ha : Admissible L p) (hL : 3 ≤ L)"));
  C("profile_three_output_equations_"+d.name,ys.every((y,i)=>t.includes("(h"+i+" : nextColumns p L "+i+" = "+y+")")));
  C("profile_exact_clock_and_prefix_"+d.name,t.endsWith("carry p L = 0 ∧ p 0 = "+xs[0]+" ∧ p 1 = "+xs[1]+" ∧ p 2 = "+xs[2]));
  C("clock_derived_not_assumed_"+d.name,!t.includes("(hng")&&b.includes("by_cases hn : carry p L = 0")&&b.includes("have hcb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)")&&b.includes("have hg : carry p L = 1 := by omega"));
  C("profile_result_same_p_"+d.name,b.endsWith("exact ⟨hng,hp0,hp1,hp2⟩"));
 }
 const b1=norm(proof(p1)),b2=norm(proof(p2)),b3=norm(proof(p3));
 C("outer_eleven_growth_rejected_with_exact_carry1",b1.includes("have he := next_column_overflow_outer p L ha.1 hg")&&b1.includes("have hl1 : carry p 1 = p 0 / 10 := by simpa only [Nat.zero_add,hl0,Nat.add_zero] using (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1"));
 C("first_chain_exact_cells",["ng_cell p L 0 0 0 11","ng_cell p L 1 0 1 14","ng_cell p L 2 1 0 10"].every(s=>b1.includes(s)));
 C("five_seventeen_growth_bound",b2.includes("growing_small_second_bound p L 5 ha (by omega) (by decide) (by decide) hg h0")&&b2.includes("rw [h1] at hbound"));
 C("second_chain_exact_cells",["ng_cell p L 0 0 0 5","ng_cell p L 1 0 1 17","ng_cell p L 2 1 1 4"].every(s=>b2.includes(s)));
 C("two_eighteen_growth_bound",b3.includes("growing_small_second_bound p L 2 ha (by omega) (by decide) (by decide) hg h0")&&b3.includes("rw [h1] at hbound"));
 C("third_chain_exact_cells",["ng_cell p L 0 0 0 2","ng_cell p L 1 0 0 18","ng_cell p L 2 0 0 11"].every(s=>b3.includes(s)));
 C("final_scalar_is_reused_eleven_head",b3.includes("obtain ⟨hp2,_hl3,_hh3⟩ := ng_eleven_head _ _ _"));
 const pb=norm(proof(pub[0]));
 C("width_four_reflection_guard",pb.includes("by_cases hfour : W = 4")&&pb.includes("columnSum_symmetric d W 1 (by omega)")&&pb.includes("have hi : W-1-1 = 2 := by omega")&&pb.includes("rw [hi,h1,h2] at hs"));
 C("three_actual_predecessor_calls",(proof(pub[0]).match(/\bactual_predecessor /g)||[]).length===3);
 C("first_same_canonical_pull",pb.includes("actual_predecessor k W d (by omega) hc hW5"));
 C("second_same_canonical_pull",pb.includes("actual_predecessor (k-1) L a (by omega) hac hL5"));
 C("third_same_canonical_pull",pb.includes("actual_predecessor ((k-1)-1) M b (by omega) hbc hM5"));
 C("first_ng_width_propagated",pb.includes("have hLW : L = W := by simpa only [nextWidth,if_pos hang] using haW")&&pb.includes("have hL5 : 5 ≤ L := by omega"));
 C("second_ng_width_propagated",pb.includes("have hML : M = L := by simpa only [nextWidth,if_pos hbng] using hbL")&&pb.includes("have hM5 : 5 ≤ M := by omega"));
 for(const [join,prevs] of [["haCols",["h0","h1","h2"]],["hbCols",["ha0","ha1","ha2"]],["hcCols",["hb0","hb1","hb2"]]])C("full_join_transports_"+join,prevs.every((h,i)=>pb.includes("(("+join+" "+i+" (by omega)).trans "+h+")")));
 C("all_profiles_applied_to_same_witnesses",pb.includes("admissible_eleven_fourteen_ten_predecessor (columnSum a L) L haa")&&pb.includes("admissible_five_seventeen_four_predecessor (columnSum b M) M hba")&&pb.includes("admissible_two_eighteen_eleven_predecessor (columnSum c N) N hca"));
 const global=sourceDeclarations(R.inputs.global.content).find(d=>d.name==="actual196_outer_one_tail"),globalType=sig(global);
 C("global_has_no_positive_time_or_width_guard",eq(binders(globalType),["t","d","W","hc","hzero"]));
 C("global_positive_second_conjunct",norm(globalType).includes("(0 < columnSum d W 1 → columnSum d W 1 ≤ columnSum d W 2 + 2 ∧ columnSum d W 2 ≤ columnSum d W 1 + 9)"));
 C("global_on_same_final_canonical",pb.includes("Actual196OuterOneGlobal.actual196_outer_one_tail (((k-1)-1)-1) c N hcc hc0"));
 C("exact_global_projection",pb.includes("have hbound := (htail.2.2.2 (by omega)).1")&&pb.endsWith("omega"));
 C("no_extra_scalar_or_search_execution",R.symbolic_assessment.new_scalar_enumerations===0&&R.symbolic_assessment.old_proof_reexecutions===0);


 const api=JSON.parse(R.docs["API_BINDINGS.json"].content),dep=JSON.parse(R.docs["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),delta=JSON.parse(R.docs["SOURCE_FORK_DELTA.json"].content);
 C("author_full_type_maps",api.module===ns&&eq(api.endpoints,[fqn])&&api.full_public_types[fqn]===raw.trim()&&api.full_expanded_types[fqn]===auditRaw.trim()&&api.raw_public_types[fqn]===raw&&api.raw_expanded_types[fqn]===auditRaw);
 C("author_full_caller_map",api.explicit_argument_counts[fqn]===9&&eq(api.argument_order[fqn],args));
 for(const role of ["source","audit"])C("documented_pair_"+role,api[role].commit===R.identity.pair&&api[role].path===R.inputs[role].path&&api[role].git_blob===R.inputs[role].pin.git_blob&&api[role].sha256===R.inputs[role].pin.sha256);
 C("author_exact_dependency_imports",eq(dep.direct_imports,imports));
 C("documented_fifteen_literal_helpers",dep.literal_helpers.length===15&&eq(dep.literal_helpers.map(x=>x.name),reused));
 for(const h of dep.literal_helpers){const d=get(h.name),pin=hashText(d.text);C("documented_donor_body_"+h.name,h.full_declaration===d.text&&pin.bytes===h.bytes&&pin.git_blob===h.git_blob_sha1&&pin.sha256===h.sha256);}
 C("foundation_source_identity",dep.accepted_api_sources.Foundation.bytes===R.inputs.foundation.pin.bytes&&dep.accepted_api_sources.Foundation.git_blob_sha1===R.inputs.foundation.pin.git_blob&&dep.accepted_api_sources.Foundation.sha256===R.inputs.foundation.pin.sha256);
 C("global_source_identity",dep.accepted_api_sources.Actual196OuterOneGlobal.bytes===R.inputs.global.pin.bytes&&dep.accepted_api_sources.Actual196OuterOneGlobal.git_blob_sha1===R.inputs.global.pin.git_blob&&dep.accepted_api_sources.Actual196OuterOneGlobal.sha256===R.inputs.global.pin.sha256);
 C("documented_global_conjunct",dep.global_used_conjunct==="((Actual196OuterOneGlobal.actual196_outer_one_tail (((k-1)-1)-1) c N hcc hc0).2.2.2 hpositive).1");
 let forward=R.inputs.donor_source.content;const frames=[];
 for(const p of delta.patches){const exact=forward.slice(p.at,p.at+p.before.length)===p.before;C("forward_fork_"+frames.length,exact,{label:p.label,at:p.at});frames.push({label:p.label,at:p.at,before:hashText(p.before),after:hashText(p.after)});forward=forward.slice(0,p.at)+p.after+forward.slice(p.at+p.before.length);}
 C("whole_source_fork_forward",delta.patches.length===11&&forward===src);
 let inverse=src;
 for(const [i,p] of [...delta.patches].reverse().entries()){const exact=inverse.slice(p.at,p.at+p.after.length)===p.after;C("inverse_fork_"+i,exact,{label:p.label,at:p.at});inverse=inverse.slice(0,p.at)+p.before+inverse.slice(p.at+p.after.length);}
 C("whole_source_fork_inverse",inverse===R.inputs.donor_source.content);
 const scalar=JSON.parse(R.docs["NEW_SCALAR_CHECKS.json"].content);C("author_new_scalar_results_only_attributed",scalar.assignments===152&&scalar.antecedents===2&&scalar.failures===0&&eq(scalar.records.map(x=>x.name),["ng_ten_after_one_zero","ng_four_after_ones"]));
 const author=JSON.parse(R.docs["AUTHOR_CHECKS.json"].content);C("author42_checks_attributed",author.checks_passed===42&&author.checks_failed===0);
 const rb=JSON.parse(R.docs["PUBLICATION_READBACK.json"].content);C("author17_plus_receipt18_reads",rb.complete_readback_count===17&&rb.complete_readbacks.length===17&&Object.keys(R.docs).length+2===18);
 const comparison=R.metadata.author_pair_to_final;C("author_pair_to_final_only_docs",comparison.too_large!==true&&comparison.files.every(x=>x.status==="added")&&eq(comparison.files.map(x=>x.filename).sort(),Object.keys(R.docs).map(n=>R.identity.prefix+"/"+n).sort()));
 const saved=JSON.parse(R.inputs.donor_saved_acceptance.content),daccept=saved.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction");
 C("actual_saved_donor_acceptance_pin",R.inputs.donor_saved_acceptance.pin.bytes===64399&&R.inputs.donor_saved_acceptance.pin.git_blob==="99568a76a08f39584638b840d559b16cfc657421"&&R.inputs.donor_saved_acceptance.pin.sha256==="dc04d8b3361b6031a389a6547f49b02189083a33ca959d30542409b23029df52");
 C("actual_saved_donor_acceptance_identity",saved.identity.run_id===51961438920&&saved.identity.job_id===160655405263&&saved.identity.run_attempt===1);
 C("donor_same_source_accepted",daccept.status==="STANDALONE_ACCEPTED_MODULE"&&daccept.source_bytes===R.inputs.donor_source.pin.bytes&&daccept.source_sha256===R.inputs.donor_source.pin.sha256&&daccept.explicit_imported_types===1);
 C("donor_three_stages_pass",daccept.stage_receipts.length===3&&daccept.stage_receipts.every(x=>x.status==="PASS")&&eq(daccept.stage_receipts.map(x=>x.name),["02-compile","02-replay","02-audit"]));
 C("donor_standard_axioms_only",Object.values(daccept.observed_axioms).length===1&&Object.values(daccept.observed_axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
 C("donor_acceptance_does_not_accept_new_module",!saved.accepted.some(x=>x.module===ns)&&saved.full_cohort_native_acceptance===false);
 C("reviewer_independent_of_new_author",R.ownership.reviewer==="/root/verification_access"&&R.ownership.author==="/root/earlier_witness_source");
 const declarations=decl.map(d=>({name:d.name,kind:d.kind,private:d.private,full_pin:hashText(d.text),type_pin:hashText(sig(d)),proof_pin:hashText(proof(d))}));
 return{schema:"p196-r134-eleven-fourteen-ten-static-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,module:ns,endpoints:[fqn],imports,options,full_public_types:{[fqn]:raw.trim()},full_expanded_types:{[fqn]:auditRaw.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:auditRaw},type_pins:{[fqn]:{raw:hashText(raw),trimmed:hashText(raw.trim()),audit_raw:hashText(auditRaw)}},argument_order:{[fqn]:args},audit_applications:{[fqn]:args.join(" ")},source_axiom_commands:sourcePrints,audit_axiom_commands:auditPrints,declarations,reuse,source_fork_frames:frames,source_fork_forward_exact:forward===src,source_fork_inverse_exact:inverse===R.inputs.donor_source.content,global_interface:{name:"P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail",type:globalType,pin:hashText(globalType)},native_executions:0,original_requests:0,new_scalar_enumerations:0};
}

