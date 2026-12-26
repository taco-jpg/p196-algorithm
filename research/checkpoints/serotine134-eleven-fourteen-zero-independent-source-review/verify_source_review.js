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


function verifyElevenFourteenZero(I){
 const checks=[],add=(group,id,ok,evidence)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob??a?.git_blob_sha1)===(b?.git_blob??b?.git_blob_sha1),J=r=>JSON.parse(r.content);
 const s=I.inputs.source.content,a=I.inputs.audit.content,module="P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction";
 const names=["admissible_eleven_fourteen_zero_impossible","actual196_eleven_fourteen_zero_impossible","actual196_eleven_five_low_incoming_bit_constraint"],ends=names.map(n=>module+"."+n),api=J(I.docs["API_BINDINGS.json"]),reuse=J(I.docs["REUSE_AND_DEPENDENCIES.json"]);
 for(const[g,records]of Object.entries({inputs:I.inputs,docs:I.docs}))for(const[n,r]of Object.entries(records))add("hash",g+"/"+n,pin(hashText(r.content),r.pin)&&(!r.reported_git||r.reported_git===r.pin.git_blob),{commit:r.commit??null,path:r.path,pin:r.pin});
 add("pins","source",I.inputs.source.pin.bytes===6646&&I.inputs.source.pin.git_blob==="7c2354213ba00c21506a24b993426ed0b31d7db2"&&I.inputs.source.pin.sha256==="1f9c5e98bd949a2330ea90b223aadbe44cd1fd8510293954ffa515b4480c04ed",I.inputs.source.pin);
 add("pins","audit",I.inputs.audit.pin.bytes===1666&&I.inputs.audit.pin.git_blob==="41bead7855c0f8caf8208a1eba3d3fa0f2ac7ebb"&&I.inputs.audit.pin.sha256==="76a5160af2f77e8269bfb0e7e8159993f49d752e46137d2c2f98bfe58ddbac21",I.inputs.audit.pin);
 for(const role of ["source","audit"])add("origin",role,I.inputs[role].commit===I.identity.pair&&pin(api.source_pins[I.inputs[role].path],I.inputs[role].pin),{commit:I.inputs[role].commit,path:I.inputs[role].path});
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 add("source","Foundation_only",eq(imports(s),["P196.Foundations.LychrelDigitSums"])&&eq(imports(s),api.imports)&&eq(imports(s),reuse.imports),imports(s));
 add("audit","candidate_import",eq(imports(a),[module]),imports(a));
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("source",line,s.includes(line),line);
 add("source","no_holes_or_bypass",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|congrArg2)\b/.test(s.replace(/#print axioms[^\n]*/g,""))&&!s.includes("set_option linter"),"No new axiom, bypass or unverified tactic alias.");
 const ds=sourceDeclarations(s),get=n=>ds.find(d=>d.name===n)?.text??"",pub=ds.filter(d=>!d.private),donors=sourceDeclarations(I.inputs.donor_3990.content);
 add("source","declaration_partition",ds.length===10&&ds.filter(d=>d.private).length===7&&eq(pub.map(d=>d.name),names),{total:10,private:7,public:3});
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},args={},apps={},examples=[...a.matchAll(/^example\b/gm)],expectedArgs=[["p","L","ha","hL","h0","h1","h2"],["k","W","d","hk","hc","hW","h0","h1","h2"],["k","W","z","v","h","d","hk","hc","hW","hz","h0","h1","h2"]];
 add("audit","full_three",examples.length===3&&api.full_type_count===3&&api.source_pair===I.identity.pair&&api.module===module,{examples:examples.length});
 for(let i=0;i<3;i++){const d=pub[i],e=ends[i],m=s.slice(d.start).match(/^theorem ([A-Za-z0-9_]+)\b/),ps=d.start+m[0].length,pe=s.indexOf(":=",ps),as=examples[i].index+examples[i][0].length,ae=a.indexOf(":=",as),ab=api.bindings[i];
 rawPublic[e]=s.slice(ps,pe);rawExpanded[e]=a.slice(as,ae);fullPublic[e]=rawPublic[e].trim();fullExpanded[e]=rawExpanded[e].trim();args[e]=binders(rawPublic[e]);apps[e]=a.slice(ae+2,a.indexOf("#print axioms",ae)).trim();
 add("types",names[i],rawPublic[e]===rawExpanded[e]&&fullPublic[e]===fullExpanded[e],{raw:hashText(rawPublic[e]),full:hashText(fullPublic[e])});
 add("callers",names[i],eq(args[e],expectedArgs[i])&&eq(args[e],ab.explicit_callers),args[e]);
 add("audit",names[i]+"/application",apps[e]===e+" "+expectedArgs[i].join(" ")&&ab.application===apps[e],apps[e]);
 add("author_api",names[i],ab.endpoint===e&&ab.type_trimmed===fullPublic[e]&&ab.type_raw===fullPublic[e],"Author type_raw uses trimmed layout; reviewer preserves literal raw slices separately.");
 }


 for(const[label,t]of [["source",s],["audit",a]])add("axioms",label,eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ends),ends);
 add("axioms","source_namespace",[...s.matchAll(/^#print axioms /gm)].every(m=>m.index>s.indexOf("namespace "+module)&&m.index<s.indexOf("end "+module)),"All three source axiom commands inside namespace.");
 const generic=get(names[0]),actual=get(names[1]),selector=get(names[2]);
 add("scope","generic_guard",fullPublic[ends[0]].includes("(ha : Admissible L p) (hL : 3 ≤ L)")&&fullPublic[ends[0]].endsWith(": False"),"Exact predecessor/output statement.");
 add("scope","actual_guard",fullPublic[ends[1]].includes("(hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)"),"Same supplied actual row, positive time and width>=4.");
 add("scope","unrestricted_v_h",fullPublic[ends[2]].includes("(hz : z ≤ 1)")&&!/v ≤ 1|h ≤ 1/.test(fullPublic[ends[2]])&&fullPublic[ends[2]].endsWith(": z ≤ v+h"),"Only z has a bit bound.");
 const reusable=["NgCell","ng_cell","same_canonical_columns","actual_predecessor"],reuseBindings=[];
 add("reuse","four_and_origin",reuse.utilities.length===4&&eq(reuse.utilities.map(x=>x.name),reusable)&&reuse.origin.commit===I.inputs.donor_3990.commit&&pin(reuse.origin.pin,I.inputs.donor_3990.pin),reuse.origin);
 for(const n of reusable){const d=get(n),old=donors.find(x=>x.name===n)?.text,r=reuse.utilities.find(x=>x.name===n);reuseBindings.push({name:n,...hashText(d)});add("reuse",n,!!old&&d===old&&d.trimEnd()===r.body&&pin(hashText(r.body),r.body_pin)&&r.origin===I.inputs.donor_3990.commit&&r.source_path===I.inputs.donor_3990.path,hashText(d));}
 add("scalar","head11",get("ng_eleven_head").includes("NgCell x 0 0 11 a b")&&get("ng_eleven_head").includes("x = 5 ∧ a = 0 ∧ b = 1"),"Actual low0/high0/output11 cell.");
 add("scalar","second14",get("ng_fourteen_second").includes("NgCell x 0 1 14 a b")&&get("ng_fourteen_second").includes("x = 17 ∧ a = 1 ∧ b = 0"),"Actual low0/high1/output14 cell.");
 add("scalar","third0",get("ng_zero_third_impossible").includes("NgCell x 1 0 0 a b")&&get("ng_zero_third_impossible").includes(": False := by"),"Actual low1/high0/output0 cell.");
 for(const n of ["ng_eleven_head","ng_fourteen_second","ng_zero_third_impossible"])add("scalar",n+"/constraints",get(n).includes("rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩")&&/\n  omega\s*$/.test(get(n)),"All six scalar constraints used by ordinary omega.");
 add("growth","bounded_terminal_bit",generic.includes("by_cases hn : carry p L = 0")&&generic.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)")&&generic.includes("have hg : carry p L = 1"),"Nonzero bounded terminal carry is one.");
 add("growth","outer_equation",generic.includes("have he := next_column_overflow_outer p L ha.1 hg")&&generic.includes("rw [h0] at he"),"The actual outer emission equation is retained.");
 add("growth","typed_carry_one_identity",generic.includes("have hl1 : carry p 1 = p 0 / 10 := by")&&generic.includes("simpa only [Nat.zero_add,hl0,Nat.add_zero] using")&&generic.includes("(folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1"),"Correct conjunction projection and explicit target type.");
 add("growth","outer_API_is_equality",I.foundation_api.find(x=>x.name==="next_column_overflow_outer").signatures[0].text.includes("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"),"No mistaken outer-equation projection.");
 add("NG","same_outer_cut",generic.includes("carry p (L-0) = 0")&&generic.includes("simpa only [Nat.sub_zero] using hng"),"Same reflected terminal carry.");
 for(const[i,t]of ["ng_cell p L 0 0 0 11 ha (by omega) hng hl0 hh0 h0","ng_cell p L 1 0 1 14 ha (by omega) hng hl1 hh1 h1","ng_cell p L 2 1 0 0 ha (by omega) hng hl2 hh2 h2"].entries())add("NG","cell"+i,generic.includes(t),t);
 add("transport","width_four_reflection",actual.includes("by_cases hfour : W = 4")&&actual.includes("columnSum_symmetric d W 1")&&actual.includes("have hi : W-1-1 = 2")&&actual.includes("rw [hi,h1,h2] at hs"),"Actual columns1/2 would be equal at W4.");
 add("transport","derive_five_before_adapter",actual.indexOf("have hW5 : 5 ≤ W")<actual.indexOf("actual_predecessor k W d hk hc hW5")&&actual.includes("actual_predecessor k W d hk hc hW5"),"No stronger public width premise.");
 add("transport","three_same_output_joins",[0,1,2].every(i=>actual.includes("((hcols "+i+" (by omega)).trans h"+i+")")),"The same a/L supplies all generic columns.");
 add("selector","unique_contrary_case",selector.includes("by_cases hs : z ≤ v+h")&&selector.includes("have hz1 : z = 1")&&selector.includes("have hv0 : v = 0")&&selector.includes("have hh0 : h = 0"),"Natural nonnegativity supplies the other zero coefficients.");
 add("selector","same_canonical_application",selector.includes("actual196_eleven_fourteen_zero_impossible k W d hk hc hW")&&selector.includes("h0 hout1 hout2"),"Same d/k/W and all original guards.");
 for(const f of I.foundation_api)for(const q of f.signatures)add("api",f.fqn,I.inputs.foundation.content.includes(q.text)&&pin(hashText(q.text),q.pin),q.pin);


 const rb=J(I.docs["PUBLICATION_READBACK.json"]);
 for(const r of [...rb.source_readbacks,...rb.documentation_readbacks]){const found=Object.values({...I.inputs,...I.docs}).find(x=>x.path===r.path);add("readback",r.path,!!found&&r.readback===true&&pin(r,found.pin),r);}
 const dc=I.metadata.__docs_compare__.data,fc=I.metadata.__final_compare__.data,scoped=dc.files.filter(f=>f.filename.startsWith(I.identity.prefix+"/"));
 add("publication","twelve_scoped_docs_only",dc.too_large!==true&&scoped.length===12&&scoped.every(f=>f.status==="added"&&!f.filename.includes("/sources/")),{scope_paths:scoped.map(f=>f.filename),other_paths_not_reviewed_as_source:dc.files.length-scoped.length});
 add("publication","receipt_only_final",fc.too_large!==true&&fc.files.length===1&&fc.files[0].status==="added"&&fc.files[0].filename===I.identity.prefix+"/PUBLICATION_READBACK.json",I.identity.final);
 const author=J(I.docs["validation/REPORT.json"]),scalar=J(I.docs["diagnostics/RESULT.json"]);
 add("provenance","author_only_static",author.checks_passed===39&&author.checks_failed===0&&author.native_acceptance===false&&author.scalar_diagnostic_reexecutions===0,{author_checks:39});
 add("provenance","diagnostic_attribution_only",scalar.assignments===228&&scalar.antecedents===2&&scalar.failures.length===0&&scalar.native_acceptance===false&&scalar.accepted_predicate_censuses_rerun===0&&I.symbolic_assessment.new_census_executed===false,{author_assignments:228,reviewer_repetitions:0});
 add("review","manual_argument_separate",I.symbolic_assessment.source_pair===I.identity.pair&&I.symbolic_assessment.native_acceptance===false&&I.source_review_complete===true,{manual_findings:I.symbolic_assessment.findings.length});
 return{checks,checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,failures:checks.filter(c=>c.status==="FAIL"),module,endpoints:ends,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:args,explicit_argument_counts:Object.fromEntries(ends.map(e=>[e,args[e].length])),audit_applications:apps,reuse_bindings:reuseBindings,declaration_bindings:ds.map(d=>({name:d.name,kind:d.kind,private:d.private,...hashText(d.text)})),type_pins:Object.fromEntries(ends.map(e=>[e,{raw:hashText(rawPublic[e]),full:hashText(fullPublic[e])}]))};
}
if(typeof module!=="undefined"&&module.exports)module.exports={verifyElevenFourteenZero};
