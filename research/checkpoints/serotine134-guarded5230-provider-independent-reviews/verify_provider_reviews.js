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




function verifyGuarded5230Providers(B) {
 const all={};
 const expected={
 chain:{module:"P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroIncomingProfile",pair:"25bec8bc3fbcef2149eda931efb68f6bb835de6f",names:["actual196_five_two_three_zero_incoming_profile","actual196_five_two_three_zero_three_predecessor_profile"],counts:[10,10],declarations:4,private_count:2,source:{bytes:12214,git_blob:"b4197edcc44097de75167599604a34a3b3850d24",sha256:"ffb93810ec910fd3c3137491caea76f1c1bc15f875db34de69978a24e6e41715"},audit:{bytes:4806,git_blob:"c71224b2d8ea3e354a41b61556b85a636e3541eb",sha256:"95fd65ab3ba1f806e400f7e0da844f9c033a304cbb27f19bf00485dfd2f3f81a"},imports:["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock","P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile"]},
 selection:{module:"P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroReturnedBitSelection",pair:"dc19d2a18da6e1c695e1c694a1e5be0e396eb1d5",names:["actual196_five_two_three_zero_returned_bit_selection"],counts:[10],declarations:1,private_count:0,source:{bytes:5307,git_blob:"0b938aae9591e0732ba912a3368620c5196c2599",sha256:"117d8ec573ae664633a29c379922c31fb094b1ff0270ba1dd0acd767992e3056"},audit:{bytes:3371,git_blob:"84dab08d8a533c470efb468568669a3ebe7173f0",sha256:"3f0a5e4fac3ac50026c414877e0f900a3791f92ec63e7b2116b90d4203151f91"},imports:["P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroIncomingProfile","P196.Actual196NongrowthAdjacency.ReturnedFourthParentBitZero"]},
 fifth:{module:"P196.Actual196NongrowthAdjacency.FiveTwoThreeZeroGuardedFifth",pair:"8bb77fa8a0a5b82ad34015cebb93fa76eda3e80b",names:["three_nongrowing_guarded_fifth_columns","growing_predecessor_guarded_fifth_column"],counts:[24,15],declarations:5,private_count:3,source:{bytes:5545,git_blob:"2677ce45fb9082b2080fc6b2c990043d55f852e2",sha256:"46f791c33699842324af8674a399ab13c678fe4baf8b5e1c2be59e2c46245a64"},audit:{bytes:1722,git_blob:"5bf68a7625a6c78b6a0c9452aa98396a8b8a98c1",sha256:"52bdd19d50fb01f7437e0cbf5c6876713c32dac9517bdcbca6b3e7c420f3b31e"},imports:["P196.Foundations.LychrelDigitSums"]}
 };
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob??a?.git_blob_sha1)===(b?.git_blob??b?.git_blob_sha1);
 const J=r=>JSON.parse(r.content),N=s=>s.replace(/\s+/g," ").trim();
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 const declaration=(s,n)=>sourceDeclarations(s).find(d=>d.name===n);
 const rawType=(d)=>d.text.slice(d.text.indexOf(d.name)+d.name.length,d.text.indexOf(":="));
 for(const role of ["chain","selection","fifth"]){
  const I=B[role],E=expected[role],s=I.inputs.source.content,a=I.inputs.audit.content,api=J(I.docs["API_BINDINGS.json"]);
  const checks=[],add=(group,id,ok,evidence=null)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
  const ds=sourceDeclarations(s),blocks=Object.fromEntries(ds.map(d=>[d.name,d.text.trimEnd()])),ends=E.names.map(n=>E.module+"."+n);
  const need=(name,tests)=>tests.forEach((t,i)=>add("proof_binding",name+"_"+(i+1),N(blocks[name]??"").includes(N(t)),t));
  for(const[group,records]of Object.entries({inputs:I.inputs,docs:I.docs}))for(const[n,r]of Object.entries(records))add("hash",group+"/"+n,pin(hashText(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),{commit:r.commit??null,path:r.path,pin:r.pin});
  for(const k of ["source","audit"]){
   add("pin",k,pin(I.inputs[k].pin,E[k]),I.inputs[k].pin);
   add("paired_origin",k,I.identity.pair===E.pair&&I.inputs[k].commit===E.pair&&api[k].commit===E.pair&&api[k].path===I.inputs[k].path&&pin(api[k],E[k]),api[k]);
   const f=I.metadata.final_source_directory.find(x=>x.path===I.inputs[k].path);
   add("final_snapshot",k,!!f&&f.sha===E[k].git_blob&&f.size===E[k].bytes,{final:I.identity.final,path:f?.path,git:f?.sha,bytes:f?.size});
  }
  add("imports","source_exact",eq(imports(s),E.imports),imports(s));
  add("imports","audit_exact",eq(imports(a),[E.module]),imports(a));
  add("namespace","source_exact",s.includes("namespace "+E.module+"\n")&&s.endsWith("end "+E.module+"\n"),E.module);
  add("safeguards","no_holes_or_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b/.test(s+a)&&!/^#eval /m.test(s+a)&&!/set_option\s+linter\./.test(s+a),null);
  const opts=[...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
  const wanted=["set_option autoImplicit false","set_option Elab.async false",...(role==="fifth"?[]:["set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])];
  add("options","exact_declared_options",eq(opts,wanted),opts);
  add("declarations","exact_count_and_public_order",ds.length===E.declarations&&ds.filter(d=>d.private).length===E.private_count&&eq(ds.filter(d=>!d.private).map(d=>d.name),E.names),ds.map(d=>({name:d.name,private:d.private})));
  add("api","module_endpoint_order",api.module===E.module&&eq(api.endpoints,ends),ends);
  const ex=[...a.matchAll(/^example\b/gm)],fullPublic={},fullExpanded={},rawPublic={},rawExpanded={},args={},apps={},typePins={};
  add("audit","complete_example_count",ex.length===E.names.length,ex.length);
  for(let i=0;i<E.names.length;i++){
   const n=E.names[i],e=ends[i],d=ds.find(d=>!d.private&&d.name===n),rp=rawType(d);
   const begin=ex[i].index+"example".length,end=a.indexOf(":=",begin),cmd=a.slice(end).search(/^#(?:print|check)\b/m),pr=cmd<0?-1:end+cmd,stop=Math.min(ex[i+1]?.index??a.length,pr<0?a.length:pr),ra=a.slice(begin,end),app=a.slice(end+2,stop).trim();
   rawPublic[e]=rp;rawExpanded[e]=ra;fullPublic[e]=rp.trim();fullExpanded[e]=ra.trim();args[e]=binders(rp);apps[e]=app;typePins[e]={raw:hashText(rp),trimmed:hashText(rp.trim())};
   add("type",n+"_literal_equality",rp===ra,typePins[e]);
   add("type",n+"_all_documentary_maps",api.raw_public_types[e]===rp&&api.raw_expanded_types[e]===ra&&api.full_public_types[e]===rp.trim()&&(!api.full_expanded_types||api.full_expanded_types[e]===ra.trim()),typePins[e]);
   const docOrder=api.argument_order??api.argument_names,docArgs=Array.isArray(docOrder)?docOrder:docOrder[e],docCount=(api.explicit_argument_counts??api.argument_counts)[e];
   add("callers",n+"_complete",args[e].length===E.counts[i]&&eq(args[e],docArgs)&&docCount===E.counts[i],args[e]);
   add("audit",n+"_full_application",N(app).replace(/^by exact /,"")===e+" "+args[e].join(" "),app);
   add("axioms",n+"_both_commands_inside_source",s.includes("#print axioms "+e)&&a.includes("#print axioms "+e)&&s.indexOf("#print axioms "+e)<s.lastIndexOf("end "+E.module),null);
  }
  add("axioms","exact_endpoint_print_sets",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ends)&&eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ends),ends);
  add("type","documented_literal_flag",role==="fifth"?(api.source_audit_full_types_match===true&&api.source_audit_raw_types_match===true):api.full_expanded_audit_matches_public_type_byte_for_byte===true,null);
  const receipt=J(I.docs["PUBLICATION_READBACK.json"]);
  const rpins=receipt.source_pins??receipt.pins;
  if(rpins)for(const k of ["source","audit"])add("publication_receipt",k,pin(rpins[k],I.inputs[k].pin),rpins[k]);
  const records=receipt.documentation_readbacks??receipt.documentation_full_readbacks??Object.entries(receipt.files).map(([path,v])=>({path,...v,pass:v.full_content_readback_exact}));
  for(const r of records){
   const k=r.path.replace(I.identity.prefix+"/",""),actual=I.docs[k]??(["source","audit"].map(x=>I.inputs[x]).find(x=>x.path===I.identity.prefix+"/"+k));
   add("publication_receipt",r.path,!!actual&&pin(r,actual.pin)&&r.pass===true,r);
  }
  add("ownership","assigned_no_competing_provider_reviewer",I.ownership.current_review_owner==="/root/verification_access"&&I.ownership.author_confirms_no_other_reviewer===true,I.ownership);
  add("review_scope","full_new_source_no_census",I.assessment.reviewed_full_source===true&&I.assessment.new_scalar_census_runs===0&&I.assessment.findings.every(x=>x.status==="PASS"),{findings:I.assessment.findings.length,new_scalar_census_runs:I.assessment.new_scalar_census_runs});
  const providerInterfaces=[],reuse=[];


  if(role==="chain"){
   const dep=J(I.docs["DEPENDENCY_STATUS.json"]),reuseDoc=J(I.docs["REUSE_AND_SOURCE_DELTA.json"]);
   const supplierRoles={"ZeroGapFiveTwoIncomingGrowth":"five_two","ZeroGapTwoElevenIncomingClock":"two_eleven","TenFourSixZeroDeeperIncomingProfile":"deeper"};
   for(const b of api.used_public_supplier_types){
    const key=supplierRoles[b.module.split(".").pop()],record=I.inputs[key],d=declaration(record.content,b.theorem),raw=d?rawType(d):"";
    add("supplier_interface",b.theorem,!!d&&!d.private&&raw.trim()===b.full_type&&eq(binders(raw),b.arguments),{source:{commit:record.commit,path:record.path,...record.pin},theorem:b.module+"."+b.theorem,arguments:binders(raw)});
    providerInterfaces.push({source:{commit:record.commit,path:record.path,...record.pin},theorem:b.module+"."+b.theorem,full_type:raw.trim(),raw_type:raw,argument_order:binders(raw),old_proof_reexecuted:false});
   }
   add("supplier_interface","five_exact_public_suppliers",providerInterfaces.length===5&&eq(providerInterfaces.map(x=>x.argument_order.length),[7,11,9,9,9]),null);
   const prof=declaration(I.inputs.two_eleven.content,"TwoElevenIncomingClockProfile");
   add("supplier_interface","clock_profile_initial_conjuncts",!!prof&&N(prof.text).includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧ carry v V = 1 ∧ carry q Q = 0 ∧"),prof?.text);
   add("supplier_interface","clock_profile_fourteen_field_destructure",s.includes("obtain ⟨hV4, _, hVQ, hrg, hqng, _, _, _, _, _, _, _, _, _⟩ := hclock"),null);
   for(const[n,record]of Object.entries({five_two:dep.five_two.source,two_eleven:dep.two_eleven.source,deeper:dep.deeper.source}))add("supplier_pin",n,pin(record,I.inputs[n].pin)&&record.commit===I.inputs[n].commit&&record.path===I.inputs[n].path,record);
   add("supplier_status","old_accepted_clock_attribution_not_new_intake",dep.two_eleven.acceptance_authority.accepted_source_git===I.inputs.two_eleven.pin.git_blob&&dep.two_eleven.original_request_by_this_lane===0&&dep.accepted_provider_reexecution===0&&dep.original_endpoint_requests===0&&dep.binary_reads===0,{two_eleven:dep.two_eleven.acceptance_authority,restore_ready:dep.two_eleven.restore_ready});
   add("supplier_status","saved_R179_source_and_audit_authority",I.docs["coordination/R179_CURRENT.md"].content.includes("source5207a3b59edc247497c92b80195729de356335ed")&&I.docs["coordination/R179_CURRENT.md"].content.includes("original239 full29 accepted")&&I.docs["coordination/R179_CURRENT.md"].content.includes("Original239 carrier17908720690 remains root179UNACQUIRED"),null);
   need("same_canonical_columns",[
    "value_injective d e L hd.2.1 he.2.1 (hd.2.2.2.trans he.2.2.2.symm)",
    "have hm : L - 1 - i < L := by omega",
    "simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]"
   ]);
   need("actual_predecessor",[
    "cases k with | zero => omega | succ k =>",
    "canonical_exists (orbit 196 k) (DecimalDigits.orbit_positive 196 (by decide) k)",
    "NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev",
    "representation_next (orbit 196 k) a (columnSum a L) L hprev (fun _ _ => rfl)",
    "have hcur : Canonical (step (orbit 196 k)) d W := hc",
    "(DecimalQuantitativeMass.decimalLength_of_canonical (step (orbit 196 k)) d W hcur).symm.trans (DecimalQuantitativeMass.decimalLength_of_canonical (step (orbit 196 k)) f (nextWidth (columnSum a L) L) hf)",
    "subst W refine ⟨a, L, hprev, ha, rfl, ?_⟩",
    "exact (hcols i hi).symm.trans heq.symm"
   ]);
   add("adapter","no_circular_width_guard",!rawType(declaration(s,"actual_predecessor")).includes("(hW")&&!rawType(declaration(s,"actual_predecessor")).includes("4 ≤ L"),rawType(declaration(s,"actual_predecessor")));
   need(E.names[0],[
    "actual_predecessor k W d hk hc",
    "have hmax : nextWidth (columnSum a L) L ≤ L+1 := by unfold nextWidth split <;> omega",
    "have hL : 4 ≤ L := by omega",
    "carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)",
    "ZeroGapFiveTwoIncomingGrowth.growing_five_two_impossible (columnSum a L) L ha (by omega) hg ht0 ht1",
    "TenFourSixZeroDeeperIncomingProfile.nongrowing_five_two_three_zero_profile (columnSum a L) L ha hL hng ht0 ht1 ht2 ht3",
    "simpa only [nextWidth, if_pos hng] using hstep",
    "exact ⟨a, hprev, ha, hng, hstep, he,"
   ]);
   need(E.names[1],[
    "actual196_five_two_three_zero_incoming_profile k W d (by omega) hc hW h0 h1 h2 h3",
    "actual_predecessor (k-1) W p (by omega) hcp",
    "have htimeQ : (k-1)-1 = k-2 := by omega",
    "actual_predecessor (k-2) Q q (by omega) hcq",
    "have htimeR : (k-2)-1 = k-3 := by omega",
    "ZeroGapTwoElevenIncomingClock.two_incoming_two_eleven_clock (columnSum r V) (columnSum q Q) V Q har haq hrqWidth hrq (by rw [hqpWidth]; omega) hqout0 hqout1",
    "simpa only [nextWidth, if_pos hqng] using hqpWidth",
    "rw [hQ] at hcq haq hqpWidth hqp hqng hqout0 hqout1 hqout2 hqout3 hVQ hrqWidth hrq",
    "have hVW : V = W-1 := by omega",
    "rw [hVW] at hcr har hV4 hrg hrqWidth hrq",
    "TenFourSixZeroDeeperIncomingProfile.nongrowing_two_eleven_one_zero_profile (columnSum q W) W haq (by omega) hqng hqout0 hqout1 hqout2 hqout3",
    "TenFourSixZeroDeeperIncomingProfile.growing_one_five_ten_nine_profile (columnSum r (W-1)) (W-1) har hV4 hrg hrout0 hrout1 hrout2 hrout3",
    "p, q, r, hcp, hcq, hcr, hap, haq, har, hV4, hpng, hqng, hrg, hpstep, hqpWidth, hrqWidth, hpd, hqp, hrq, hpcols, hpl, hph",
    "hha, hhb, hhc, hhe, rfl, rfl, rfl, rfl"
   ]);
   add("time","explicit_public_guards",fullPublic[ends[0]].includes("(hk : 0 < k)")&&fullPublic[ends[1]].includes("(hk : 3 ≤ k)")&&ends.every(e=>fullPublic[e].includes("(hW : 5 ≤ W)")),null);
   for(const fragment of [
    "Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) r (W-1)",
    "[2,11,1,0]","[0,0,1,0,0]","[0,1,0,0,0]",
    "[1,5,10,9]","[0,0,0,1,1]","[0,0,1,1,1]",
    "[10,4+9*a,6+9*b,3+9*c]","[0,1,a,b,c]","[1,a,b,c,e]"
   ])add("complete_history",fragment,N(fullPublic[ends[1]]).includes(N(fragment)),fragment);
   add("complete_history","three_whole_column_joins",(fullPublic[ends[1]].match(/∀ i : Nat, i < W →/g)||[]).length===3,null);
   for(const bit of ["a","b","c","e"])add("actual_bits",bit,fullPublic[ends[1]].includes(bit+" = carry (columnSum r (W-1))")&&fullPublic[ends[1]].includes(bit+" ≤ 1"),null);
   const corr=J(I.docs["LOCATION_LAYOUT_CORRECTION.json"]),before=s.replace(corr.replacement.after,corr.replacement.before);
   add("historical_layout","exact_documented_source_inverse",corr.current_pair===E.pair&&s.split(corr.replacement.after).length===2&&pin(hashText(before),corr.source_before)&&before.replace(corr.replacement.before,corr.replacement.after)===s,corr.replacement);
   add("historical_layout","audit_unchanged",pin(corr.audit_before,I.inputs.audit.pin)&&pin(corr.audit_after,I.inputs.audit.pin),null);
   add("historical_layout","argument_old_pair_is_transparently_preserved",I.docs["ARGUMENT.md"].content.includes(corr.previous_pair)&&corr.native_failure_of_this_draft===false&&corr.whitespace_only===true,{historical_pair:corr.previous_pair,current_pair:corr.current_pair});
   for(const f of I.foundation_api)for(const sig of f.signatures)add("foundation_api",f.fqn+"_"+hashText(sig.text).git_blob,I.inputs.foundation.content.includes(sig.text)&&pin(hashText(sig.text),sig.pin),sig.pin);
   reuse.push({kind:"Two private canonical adapters fully reviewed here; existing public clocks/profiles reused",old_provider_proof_reexecution:false,source_peer_locator_invented:false});
  }
  if(role==="selection"){
   const dep=J(I.docs["DEPENDENCY_AND_REUSE_BINDINGS.json"]),p=dep.accepted_bit_supplier,r=I.inputs.returned_fourth,d=declaration(r.content,p.endpoint),raw=rawType(d);
   add("supplier_interface","returned_fourth_full_type",raw.trim()===p.full_public_type&&pin(r.pin,p)&&r.commit===p.commit&&r.path===p.path,{source:{commit:r.commit,path:r.path,...r.pin},full_type:raw.trim(),arguments:binders(raw)});
   providerInterfaces.push({source:{commit:r.commit,path:r.path,...r.pin},theorem:p.module+"."+p.endpoint,full_type:raw.trim(),raw_type:raw,argument_order:binders(raw),old_proof_reexecuted:false});
   const cd=declaration(I.inputs.chain.content,"actual196_five_two_three_zero_three_predecessor_profile"),cr=rawType(cd);
   add("supplier_interface","same_current_chain",I.inputs.chain.content===B.chain.inputs.source.content&&I.inputs.chain.commit===expected.chain.pair&&pin(I.inputs.chain.pin,dep.canonical_chain_supplier),null);
   providerInterfaces.push({source:{commit:I.inputs.chain.commit,path:I.inputs.chain.path,...I.inputs.chain.pin},theorem:expected.chain.module+"."+cd.name,full_type:cr.trim(),raw_type:cr,argument_order:binders(cr),current_bundle_review:"chain",native_acceptance:false});
   let transformed=cr;for(const[before,after]of dep.exact_type_transformation){add("type_transformation",before,transformed.split(before).length===2,{before,after});transformed=transformed.replace(before,after);}
   add("type_transformation","entire_conclusion_exact",transformed===rawPublic[ends[0]],{forward_type_pin:hashText(transformed),actual_type_pin:hashText(rawPublic[ends[0]])});
   let inverted=rawPublic[ends[0]];for(const[before,after]of [...dep.exact_type_transformation].reverse())inverted=inverted.replace(after,before);
   add("type_transformation","complete_inverse",inverted===cr,null);
   need(E.names[0],[
    "FiveTwoThreeZeroIncomingProfile.actual196_five_two_three_zero_three_predecessor_profile k W d (by omega) hc (by omega) h0 h1 h2 h3",
    "ReturnedFourthParentBitZero.actual196_returned_fourth_affine_parent_first_bit_zero (k-3) (W-1) a b c r (by omega) hcr (by omega) ha hb hcb hr0 hr1 hr2 hr3",
    "p, q, r, hcp, hcq, hcr, hap, haq, har, hV4, hpng, hqng, hrg, hpstep, hqstep, hrstep, hpd, hqp, hrq, hpcols, hpl, hph, hqcols, hql, hqh",
    "b, c, e, hb, hcb, he, hac.symm.trans ha0, hbc, hcc, hec",
    "simpa only [ha0, Nat.mul_zero, Nat.add_zero] using hrcols",
    "simpa only [ha0] using hrl",
    "simpa only [ha0] using hrh"
   ]);
   add("guards","k7_W6_match_actual_supplier",fullPublic[ends[0]].includes("(hk : 7 ≤ k)")&&fullPublic[ends[0]].includes("(hW : 6 ≤ W)")&&raw.includes("(hk : 4 ≤ k)")&&raw.includes("(hW : 5 ≤ W)"),null);
   add("reuse","no_private_or_scalar_proof",ds.length===1&&ds[0].private===false&&dep.private_helpers_authored===0&&dep.provider_proofs_copied===0&&dep.scalar_cases_run===0,null);
   add("history","all_three_canonical_rows",["(k-1)) p W","(k-2)) q W","(k-3)) r (W-1)"].every(x=>fullPublic[ends[0]].includes(x)),null);
   add("history","all_three_whole_joins",(fullPublic[ends[0]].match(/∀ i : Nat, i < W →/g)||[]).length===3,null);
   add("history","all_surviving_actual_bits",["b","c","e"].every(x=>fullPublic[ends[0]].includes(x+" = carry (columnSum r (W-1))")&&fullPublic[ends[0]].includes(x+" ≤ 1")),null);
   add("dependency","original_supplier_reused_no_acquisition",p.acceptance.original_proof_reexecuted===false&&p.object_custody_inspected===false&&dep.original_object_requests===0,null);
   reuse.push({kind:"Exact public theorem composition only",bit_supplier:p,private_proof_copies:0,independently_reviewed_chain_in_current_bundle:true});
  }


  if(role==="fifth"){
   const dep=J(I.docs["REUSE_AND_DEPENDENCY_BINDINGS.json"]),donor=I.inputs.source35_donor,old=declaration(donor.content,"folded_step"),now=declaration(s,"folded_step"),review=J(I.inputs.source35_donor_review);
   add("reuse","folded_step_exact",old.text.trimEnd()===now.text.trimEnd(),{donor:{commit:donor.commit,path:donor.path,...donor.pin},declaration_pin:hashText(now.text.trimEnd())});
   add("reuse","genuine_donor_source_review",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===donor.commit&&pin(review.source,donor.pin)&&review.source.path===donor.path&&review.checks_failed===0&&review.blockers.length===0,{review:{commit:I.inputs.source35_donor_review.commit,path:I.inputs.source35_donor_review.path,...I.inputs.source35_donor_review.pin},source:review.source});
   add("reuse","donor_not_imported",imports(s).length===1&&!imports(s).includes(review.module),imports(s));
   for(const[n,t]of Object.entries(api.foundation_apis))add("foundation_api",n,I.inputs.foundation.content.includes(t),{signature:t,pin:hashText(t)});
   add("foundation_api","exact_foundation",pin(dep.foundation,I.inputs.foundation.pin),dep.foundation);
   add("private_scalars","two_new_names",eq(dep.new_private_scalars,["three_fifth_scalar","growing_fifth_scalar"]),dep.new_private_scalars);
   need("three_fifth_scalar",[
    "(hHe : H ≤ e)",
    "(hXY : Y+20=2*X+1+r)",
    "(hYZ : Z=2*Y+s)",
    "(hZQ : e+9*H=2*Z+t)",
    "by_cases hH0 : H=0",
    "have hH1 : H=1 := by omega"
   ]);
   add("private_scalars","six_conjuncts_in_both_H_cases",(blocks.three_fifth_scalar.match(/refine ⟨\?_,\?_,\?_,\?_,\?_,\?_⟩/g)||[]).length===2,null);
   need("growing_fifth_scalar",[
    "(hback : delta=(A+J)/10)",
    "(hemit : (A+c)%10+(3+9*c+delta)%10=9+H)",
    "rcases (by omega : c=0 ∨ c=1) with rfl | rfl",
    "rcases (by omega : delta=0 ∨ delta=1) with rfl | rfl",
    "rcases (by omega : H=0 ∨ H=1) with rfl | rfl",
    "all_goals refine ⟨?_,?_⟩ <;> omega"
   ]);
   add("private_scalars","shared_quotient_no_independent_residue",rawType(declaration(s,"growing_fifth_scalar")).includes("delta=(A+J)/10")&&!rawType(declaration(s,"growing_fifth_scalar")).includes("A ≤ 18"),rawType(declaration(s,"growing_fifth_scalar")));
   need(E.names[0],[
    "folded_step x W 4 1 1 (y 4) hx hxng hi hxl hxh hxy",
    "folded_step y W 4 0 0 (z 4) hy hyng hi hyl hyh hyz",
    "folded_step z W 4 0 0 (e+9*H) hz hzng hi hzl hzh hzq",
    "have hfour : 4+1=5 := rfl",
    "simp only [hfour, Nat.add_zero] at hr hxlow hxback hxe hs hylow hyback hye ht hzlow hzback hze",
    "have hxc1 : carry x 5=1 := by omega",
    "have hyc0 : carry y 5=0 := by omega",
    "have hzc0 : carry z 5=0 := by omega",
    "have hXY : y 4+20=2*x 4+1+carry x (W-5) := by omega",
    "have hYZ : z 4=2*y 4+carry y (W-5) := by omega",
    "have hZQ : e+9*H=2*z 4+carry z (W-5) := by omega",
    "three_fifth_scalar (x 4) (y 4) (z 4) (carry x (W-5)) (carry y (W-5)) (carry z (W-5)) e H hr hs ht he hHe hXY hYZ hZQ",
    "exact ⟨hX,hY,hZ,hR,hS,hT,hxc1,hyc0,hzc0⟩"
   ]);
   add("parser_layout","normalization_locations_on_one_line",s.split("\n").some(x=>x.includes("simp only [hfour, Nat.add_zero] at hr hxlow hxback hxe hs hylow hyback hye ht hzlow hzback hze")),null);
   need(E.names[1],[
    "have hi : 4<L := by omega",
    "have hj : 3<L := by omega",
    "carry_bounded p L ha.2.2.1",
    "have hJ : carry p (L-5)≤1 := hb (L-5) (Nat.sub_le L 5)",
    "(folded_carry_transition p L 4 hi ha.2.2.2.1).2",
    "simpa only [hph,show L-1-4=L-5 by omega] using hback",
    "folded_delay_update p L 3 hj ha.2.2.2.1",
    "simpa only [show 3+1=4 from rfl,show L-1-3=L-4 by omega,hp3,hph] using hdigit",
    "folded_emission_overflow p L 4 hi hg",
    "simpa only [hnext,hpl,hdigit'] using hem.symm",
    "change (p 4+carry p 4)/10=(p 4+c)/10",
    "growing_fifth_scalar (p 4) (carry p (L-5)) c delta H hJ hc hd hH hback' hem'",
    "exact ⟨hA,hlow.trans hC⟩"
   ]);
   const f0=fullPublic[ends[0]],f1=fullPublic[ends[1]];
   for(const t of [
    "(hW : 5 ≤ W)","(hxng : carry x W=0)","(hyng : carry y W=0)","(hzng : carry z W=0)",
    "(hxl : carry x 4=1)","(hxh : carry x (W-4)=1)","(hyl : carry y 4=0)","(hyh : carry y (W-4)=0)","(hzl : carry z 4=0)","(hzh : carry z (W-4)=0)",
    "(hxy : nextColumns x W 4=y 4)","(hyz : nextColumns y W 4=z 4)","(hzq : nextColumns z W 4=e+9*H)","(he : e ≤ 1)","(hHe : H ≤ e)"
   ])add("explicit_guards",t,f0.includes(t),t);
   add("explicit_guards","growing_width_clock_shared_cuts",["(hL : 5 ≤ L)","(hg : carry p L=1)","(hp3 : p 3=3+9*c)","(hpl : carry p 4=c)","(hph : carry p (L-4)=delta)","(hnext : nextColumns p L 4=9+H)"].every(x=>f1.includes(x)),null);
   add("conclusions","nine_and_two_exact_facts",N(f0.slice(f0.lastIndexOf(" :")+2)).includes(N("x 4=9+H ∧ y 4=2*H ∧ z 4=5*H ∧ carry x (W-5)=1 ∧ carry y (W-5)=H ∧ carry z (W-5)+H=e ∧ carry x 5=1 ∧ carry y 5=0 ∧ carry z 5=0"))&&f1.includes("p 4=6+H+9*delta ∧ carry p 5=delta"),null);
   const cp=J(I.docs["CHECKPOINT.json"]);
   add("attachment","explicitly_unresolved",cp.actual_original_caller_attachment===false&&dep.actual_caller_attachment==="PENDING_EXPLICIT_GUARDS"&&cp.new_scalar_census_runs===0,null);
   reuse.push({kind:"One exact private Foundation-derived donor; two new scalars and two new public proofs",donor:dep.donor,genuine_source_review:{commit:I.inputs.source35_donor_review.commit,path:I.inputs.source35_donor_review.path,...I.inputs.source35_donor_review.pin},imported_donor:false});
  }
  add("status","author_native_pending",api.native_acceptance===false&&receipt.native_acceptance===false,null);
  const failed=checks.filter(x=>x.status!=="PASS");
  all[role]={schema:"p196-r134-guarded5230-provider-source-checks-v1",module:E.module,endpoints:ends,checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,failures:failed,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:args,explicit_argument_counts:Object.fromEntries(ends.map((e,i)=>[e,E.counts[i]])),audit_applications:apps,type_pins:typePins,provider_interfaces:providerInterfaces,reuse,declaration_bindings:ds.map(d=>({name:d.name,kind:d.kind,private:d.private,signature_pin:hashText(rawType(d)),declaration_pin:hashText(d.text.trimEnd())})),manual_mathematical_findings:I.assessment.findings};
 }
 return {schema:"p196-r134-guarded5230-provider-bundle-checks-v1",results:all,checks_passed:Object.values(all).reduce((n,r)=>n+r.checks_passed,0),checks_failed:Object.values(all).reduce((n,r)=>n+r.checks_failed,0),new_scalar_census_runs:0,native_executions:0};
}
