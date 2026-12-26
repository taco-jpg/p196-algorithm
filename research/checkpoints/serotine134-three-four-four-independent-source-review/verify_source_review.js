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
function verifyThreeFourFour(I){
 const checks=[],add=(group,id,ok,evidence)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob??a?.git_blob_sha1)===(b?.git_blob??b?.git_blob_sha1);
 const J=x=>JSON.parse(x.content),s=I.inputs.source.content,a=I.inputs.audit.content,api=J(I.docs["API_BINDINGS.json"]),reuse=J(I.docs["REUSE_AND_DEPENDENCY_BINDINGS.json"]),trace=J(I.docs["PROOF_TRACE.json"]);
 const module="P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction";
 const names=["actual196_three_four_four_impossible","actual196_six_eight_nine_growing_incoming_profile"],ends=names.map(n=>module+"."+n);
 for(const [group,records]of Object.entries({inputs:I.inputs,docs:I.docs,historical:I.historical_docs}))for(const [name,r]of Object.entries(records))add("hash",group+"/"+name,pin(hashText(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),{commit:r.commit??null,path:r.path,pin:r.pin});
 add("pins","source_exact",I.inputs.source.commit===I.identity.pair&&I.inputs.source.pin.bytes===50198&&I.inputs.source.pin.git_blob==="c82271a256fca3a429b18c7c68e1310f10b81eb0"&&I.inputs.source.pin.sha256==="1ef40143e5aff08b76ef360d7b4392457e0669d0f7a31f552f8c9c0485fdd21e",I.inputs.source.pin);
 add("pins","audit_exact",I.inputs.audit.commit===I.identity.pair&&I.inputs.audit.pin.bytes===1782&&I.inputs.audit.pin.git_blob==="d3b22a7bdd1fc995b464531a5912aac61e576916"&&I.inputs.audit.pin.sha256==="c251b2dcbd14c3d8a38cc200c1179098f94963b1f8508639f011c147c90b22dd",I.inputs.audit.pin);
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 const direct=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"];
 add("source","direct_imports",eq(imports(s),direct)&&eq(imports(s),api.direct_imports)&&eq(imports(a),[module])&&eq(reuse.accepted_direct_imports,direct)&&eq(reuse.unaccepted_module_imports,[]),direct);
 const opts=[...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
 add("source","strict_options",eq(opts,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]),opts);
 add("source","no_holes_or_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""))&&!s.includes("linter.")&&!s.includes("warningAsError false"),{current_native_actions:0});
 const ds=sourceDeclarations(s),priv=ds.filter(d=>d.private),pub=ds.filter(d=>!d.private);
 add("source","declaration_inventory",ds.length===57&&priv.length===55&&pub.length===2&&eq(pub.map(x=>x.name),names),{total:57,private:55,public:2});
 const get=n=>ds.find(d=>d.name===n)?.text??"";
 const rawPublic={},fullPublic={},rawExpanded={},fullExpanded={},argumentOrder={},examples=[...a.matchAll(/^example\b/gm)];
 for(let i=0;i<pub.length;i++){const p=pub[i],e=ends[i],begin=p.start+("theorem "+p.name).length;rawPublic[e]=s.slice(begin,s.indexOf(":=",begin));fullPublic[e]=rawPublic[e].trim();const b=examples[i].index+examples[i][0].length;rawExpanded[e]=a.slice(b,a.indexOf(":=",b));fullExpanded[e]=rawExpanded[e].trim();argumentOrder[e]=binders(rawPublic[e]);
 add("types",e,rawPublic[e]===rawExpanded[e]&&eq(argumentOrder[e],["k","W","d","hk","hcanon","hW","h0","h1","h2"])&&argumentOrder[e].length===9,{raw_bytes:hashText(rawPublic[e]).bytes,trimmed:hashText(fullPublic[e]),callers:argumentOrder[e]});
 add("audit",e,a.includes(e+" k W d hk hcanon hW h0 h1 h2")&&api.explicit_argument_counts[e]===9&&eq(api.argument_order[e],argumentOrder[e]),{direct_term:true,arguments:9});
 }
 add("types","all_raw_full_maps",examples.length===2&&eq(api.endpoints,ends)&&api.module===module&&api.reviewed_commit===I.identity.pair&&eq(api.raw_public_types,rawPublic)&&eq(api.raw_expanded_types,rawExpanded)&&eq(api.full_public_types,fullPublic)&&eq(api.full_expanded_types,fullExpanded)&&api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_and_audit_byte_identical===true,{raw_equal:true,full2:true});
 for(const role of ["source","audit"])add("api",role+"_origin",api[role].commit===I.identity.pair&&api[role].path===I.inputs[role].path&&pin(api[role],I.inputs[role].pin)&&api[role].git_blob_sha1===I.inputs[role].pin.git_blob,api[role]);
 const cmd=t=>[...t.matchAll(/^#print axioms (.+)$/gm)];
 add("axioms","source_audit_full2",eq(cmd(s).map(x=>x[1]),ends)&&eq(cmd(a).map(x=>x[1]),ends)&&eq(api.source_axiom_commands,ends.map(x=>"#print axioms "+x))&&eq(api.audit_axiom_commands,ends.map(x=>"#print axioms "+x)),{source:ends,audit:ends,actual_axiom_output:"NATIVE_PENDING"});
 add("axioms","commands_inside_namespace",eq([...s.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[module])&&eq([...s.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[module])&&cmd(s).every(x=>x.index>s.indexOf("namespace "+module)&&x.index<s.lastIndexOf("end "+module)),{namespace:module});
 add("types","guards_and_exact_prefix",fullPublic[ends[0]].includes("(hk : 7 ≤ k)")&&fullPublic[ends[1]].includes("(hk : 8 ≤ k)")&&Object.values(fullPublic).every(x=>x.includes("(hW : 5 ≤ W)")&&x.includes("(hcanon : Canonical (orbit 196 k) d W)")),{first_time:7,second_time:8,width:5});
 const survivor=fullPublic[ends[1]];
 for(const [id,t]of Object.entries({same_time:"Canonical (orbit 196 (k-1)) u L",admissible:"Admissible L (columnSum u L)",width:"5 ≤ L",clock:"carry (columnSum u L) L = 1 ∧ L+1 = W",whole_width:"nextWidth (columnSum u L) L = W",whole_columns:"nextColumns (columnSum u L) L i = columnSum d W i",bits:"a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1",prefix:"= [15,2+9*a,7+9*c]",low:"= [0,1,a,c]",high:"= [1,a,c,h]"}))add("surviving_cover",id,survivor.includes(t),t);
 add("reuse","13_exact_42_new",reuse.private_reuse_count===13&&reuse.exact_private_donors.length===13&&reuse.new_private_declarations===42&&reuse.new_public_endpoints===2&&priv.length-reuse.exact_private_donors.length===42,{copied:13,new_private:42});
 for(const f of reuse.exact_private_donors){const donor=Object.values(I.inputs).find(x=>x.commit===f.source&&x.path===f.path);add("reuse",f.name,!!donor&&get(f.name)===f.text&&s.split(f.text).length===2&&donor.content.split(f.text).length===2&&pin(hashText(f.text),f.pin),{donor_commit:f.source,donor_path:f.path,pin:f.pin});}
 add("reuse","pending_donor_not_imported",!imports(s).some(x=>/BitSelection/.test(x))&&reuse.donor_status_qualification.includes("c7c287 BitSelection donor remains source-only")&&reuse.native_acceptance===false,{current_module_pending:true,inline_helper_provenance_only:true});
 add("api","foundation_source_pin",pin(I.inputs.foundation.pin,reuse.foundation.source)&&I.inputs.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2",I.inputs.foundation.pin);
 for(const f of I.foundation_api)add("api",f.fqn,f.signatures.length===1&&I.inputs.foundation.content.includes(f.signatures[0].text)&&pin(hashText(f.signatures[0].text),f.signatures[0].pin),{signature:f.signatures[0].text,pin:f.signatures[0].pin});
 const glob=I.inputs.global.content,marker="theorem actual196_outer_one_tail",pos=glob.indexOf(marker),gtype=glob.slice(pos+marker.length,glob.indexOf(":=",pos)).trim();
 add("api","accepted_Global_literal_type",pin(I.inputs.global.pin,reuse.accepted_global.source)&&I.inputs.global.commit===reuse.accepted_global.source_commit&&I.inputs.global.path===reuse.accepted_global.source_path&&gtype===reuse.accepted_global.full_used_type,{endpoint:reuse.accepted_global.used_endpoint,type:gtype});
 add("api","Global_no_extra_time_or_width_hypothesis",!gtype.includes("0 < t")&&!gtype.includes("4 ≤ W")&&gtype.includes("columnSum d W 1 ≤ 10")&&gtype.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"),{accepted_type_used_verbatim:true});
 add("transport","same_actual_adapter",["canonical_exists (orbit 196 k)","DecimalDigits.orbit_positive","NormalizationBridge.canonical_admissible","representation_next","DecimalQuantitativeMass.decimalLength_of_canonical","same_canonical_columns"].every(x=>get("actual_predecessor").includes(x))&&get("same_canonical_columns").includes("value_injective"),"Canonical existence, same numeric value, canonical length uniqueness, digit injectivity and whole-column equality.");
 add("transport","actual_width_lower_bound",get("actual_predecessor").includes("(hk : 0 < k)")&&get("actual_predecessor").includes("(hW : 5 ≤ W)")&&get("actual_predecessor").includes("have hmax : nextWidth (columnSum a L) L ≤ L+1")&&get("actual_predecessor").includes("have hL : 4 ≤ L"),{caller_width:5,raw_predecessor_width:4});
 add("transport","same_upper_cut",get("high_transition").includes("(folded_carry_transition p L i hfit ha.2.2.2.1).2")&&get("ng_cell").includes("(carry p (L-(i+1)))"),"Reflected carry is from the SAME input p/L.");
 for(const f of trace.local_nongrowing_profiles){const generic=get(f.name),actual=get("actual_"+f.name);
 add("profiles",f.name,!!generic&&generic.includes("carry p L = 0")&&[f.head,f.second,f.third].every(x=>generic.includes(x))&&generic.includes("ng_cell p L 2")&&generic.replace(/\s+/g,"").includes("=["+f.low.join(",")+"]")&&generic.replace(/\s+/g,"").includes("=["+f.high.join(",")+"]"),{out:f.out,input:f.p,low:f.low,high:f.high});
 add("profiles","actual_"+f.name,!!actual&&actual.includes("actual_predecessor")&&actual.includes(f.name+" (columnSum")&&actual.includes("Canonical (orbit 196 (k-1)) a W")&&actual.includes("∀ i : Nat, i < W")&&actual.includes("nextColumns (columnSum a W) W i = columnSum d W i")&&actual.includes("simpa only [nextWidth,if_pos hng] using hwidth"),{clock:0,width_preserved:true,same_time:"k-1"});
 }
 for(const name of ["actual_three_four_four_growing_parent","actual_three_two_ten_growing_parent",names[1]])add("width",name,get(name).includes("by_cases hfour : L = 4")&&get(name).includes("columnSum_symmetric u L 1")&&get(name).includes("have hi : L-1-1 = 2")&&get(name).includes("rw [hi,hp1,hp2] at hs")&&get(name).includes("have hL5 : 5 ≤ L"),{initial_bound:4,derived:5,reflection_indices:[1,2]});
 add("growth","actual_even_second_Global",get("actual_three_even_second_grows").includes("actual196_outer_one_tail\n        (k-1) a L hprev hp0")&&get("actual_three_even_second_grows").includes("have hcap := hglobal.1")&&get("actual_three_even_second_grows").includes("ng_three_even_second"),"Same predecessor outer1/second11+j is excluded with Global first conjunct.");
 add("growth","minimum_nine_retained",get("growing_minimum_second").includes("have hx9 : x = 9")&&get("growing_minimum_second").includes("(_hb : h = (x+j)/10)")&&get("growing_minimum_second").includes("refine ⟨hx9,?_,hh0,?_⟩"),"Actual x9 wrap and its backward cut are explicit.");
 const publicOne=get(names[0]);
 for(const [id,token]of Object.entries({first_parent:"actual_three_four_four_growing_parent k W d",second_parent:"actual_incoming_twelve_one_three (k-1) (W-1)",zero_third:"actual_incoming_six_zero (k-2) (W-1)",zero_fourth:"actual_incoming_three_zero (k-3) (W-1)",one_third:"actual_incoming_six_five (k-2) (W-1)",one_fourth:"actual_three_two_ten_growing_parent (k-3) (W-1)",one_fifth:"actual_incoming_twelve_nine (k-4) ((W-1)-1)",one_sixth:"actual_incoming_six_four (k-5) ((W-1)-1)",one_final:"actual_three_two_five_impossible (k-6) ((W-1)-1)"}))add("times",id,publicOne.includes(token),token);
 add("times","all_subtractions_explicit",[2,3,4,5,6].every(j=>publicOne.includes("(k-"+(j-1)+")-1 = k-"+j)),{last_positive_request:"k-6",last_actual_predecessor:"k-7",guard:7});
 add("global_use","zero_branch_lower_bound",publicOne.includes("(k-4) z (W-1) hcz hz0")&&publicOne.includes("have hlower := (hglobal.2.2.2 hpositive).1")&&publicOne.includes("rw [hz1,hz2] at hlower"),"Global applied to SAME [1,10,2+c].");
 add("global_use","final_three_two_five",get("actual_three_two_five_impossible").includes("actual_three_even_second_grows k W 0")&&get("actual_three_two_five_impossible").includes("growing_three_two_prefix")&&get("actual_three_two_five_impossible").includes("rw [hout2,hp1,hl2,hh2] at he2"),"NG is excluded via actual Global; G has delayed summand9>5.");
 add("surviving_cover","only_NG_removed",get(names[1]).includes("exact actual196_three_four_four_impossible (k-1) W u")&&get(names[1]).includes("growing_six_eight_nine_profile")&&get(names[1]).includes("hprev,ha,hL5,hg,hLG,hwidth,hcols"),"Full actual grower retained without occurrence claim.");
 const correction=J(I.docs["GLOBAL_USE_METADATA_CORRECTION.json"]),oldReuse=J(I.historical_docs["REUSE_AND_DEPENDENCY_BINDINGS.json"]),oldManifest=J(I.historical_docs["INPUT_MANIFEST.json"]),newManifest=J(I.docs["INPUT_MANIFEST.json"]);
 const rebuilt=JSON.parse(JSON.stringify(oldReuse));rebuilt.accepted_global.used_conjunct=correction.after;
 const inverse=JSON.parse(JSON.stringify(reuse));inverse.accepted_global.used_conjunct=correction.before;
 add("correction","field_forward_inverse",oldReuse.accepted_global.used_conjunct===correction.before&&reuse.accepted_global.used_conjunct===correction.after&&eq(rebuilt,reuse)&&eq(inverse,oldReuse)&&correction.source_changed===false&&correction.audit_changed===false,"Only one stale helper description, no source/audit edit.");
 const pinOld=oldManifest.documentary_files.find(x=>x.path.endsWith("/REUSE_AND_DEPENDENCY_BINDINGS.json")),pinNew=newManifest.documentary_files.find(x=>x.path.endsWith("/REUSE_AND_DEPENDENCY_BINDINGS.json"));const mf=JSON.parse(JSON.stringify(oldManifest));Object.assign(mf.documentary_files.find(x=>x.path===pinOld.path),pinNew);
 add("correction","manifest_only_dependency_pin",pin(pinOld,I.historical_docs["REUSE_AND_DEPENDENCY_BINDINGS.json"].pin)&&pin(pinNew,I.docs["REUSE_AND_DEPENDENCY_BINDINGS.json"].pin)&&eq(mf,newManifest),"Updated dependency-document hash/size only.");
 for(const f of newManifest.documentary_files){const r=Object.values(I.docs).find(x=>x.path===f.path);add("manifest",f.path,!!r&&pin(r.pin,f),f);}
 const cp=I.metadata.correction_paths.data,rp=I.metadata.receipt_paths.data;
 add("correction","actual_three_document_paths",cp.too_large!==true&&cp.files.length===3&&eq(cp.files.map(x=>x.filename.split("/").pop()).sort(),["GLOBAL_USE_METADATA_CORRECTION.json","INPUT_MANIFEST.json","REUSE_AND_DEPENDENCY_BINDINGS.json"]),cp.files.map(x=>({path:x.filename,status:x.status})));
 add("correction","receipt_only_final",rp.too_large!==true&&rp.files.length===1&&rp.files[0].filename.endsWith("/GLOBAL_USE_CORRECTION_READBACK.json")&&rp.files[0].status==="added",{final:I.identity.final});
 for(const role of ["source","audit"]){const r=I.inputs[role],m=I.metadata.current_sources.data.find(x=>x.path===r.path);add("publication",role+"_unchanged_at_final",m?.sha===r.pin.git_blob&&m?.size===r.pin.bytes&&m?.type==="file",{commit:I.identity.final,...r.pin});}
 for(const [name,r]of Object.entries(I.docs)){const m=I.metadata.current_final_directory.data.find(x=>x.name===name);add("publication","current_"+name,m?.sha===r.pin.git_blob&&m?.size===r.pin.bytes,r.pin);}
 const author=J(I.docs["AUTHOR_CHECKS.json"]),prov=J(I.docs["PROVENANCE.json"]);
 add("provenance","separate_author_static_and_scalar",author.checks_passed===53&&author.checks_failed===0&&author.native_acceptance===false&&prov.new_scalar_diagnostic.assignments===3192&&prov.new_scalar_diagnostic.failures===0&&prov.complementary_symbolic_check.status.includes("no source/API/native approval"),{author_static:53,author_scalar_assignments:3192,reviewer_census_repetitions:0});
 add("provenance","independent_current_review",I.prior_assistance.kind==="SYMBOLIC_CHAIN_CROSS_CHECK_ONLY"&&I.prior_assistance.source_approval===false&&I.symbolic_assessment.native_acceptance===false&&I.symbolic_assessment.new_scalar_census_executed===false,{source_author:"R126",current_reviewer:"R134",copied_ng_0_0_4_origin:"R134-authored accepted donor, disclosed"});
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,failures:checks.filter(x=>x.status==="FAIL"),module,endpoints:ends,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:argumentOrder,explicit_argument_counts:Object.fromEntries(ends.map(e=>[e,argumentOrder[e].length])),type_pins:Object.fromEntries(ends.map(e=>[e,{raw:hashText(rawPublic[e]),full:hashText(fullPublic[e])}]))};
}
if(typeof module!=="undefined"&&module.exports)module.exports={verifyThreeFourFour};
