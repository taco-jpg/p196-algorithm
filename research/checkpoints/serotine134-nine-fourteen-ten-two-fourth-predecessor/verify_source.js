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
function verifyFourthSource(I,H) {
  const checks=[];const C=(id,ok)=>checks.push({id,pass:!!ok});
  const decl=(s,n)=>{const re=new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b[\\s\\S]*?(?=^(?:private )?(?:def|theorem) |^/--|^#print|^end |$(?![\\s\\S]))","m");return s.match(re)?.[0];};
  const pstart=I.source.indexOf("theorem "+I.endpoint_short)+("theorem "+I.endpoint_short).length;
  const astart=I.audit.indexOf("example")+"example".length;
  const sr=I.source.slice(pstart,I.source.indexOf(":=",pstart)),ar=I.audit.slice(astart,I.audit.indexOf(":=",astart));
  C("actual_source_pin",JSON.stringify(H(I.source))===JSON.stringify(I.source_pin));
  C("actual_audit_pin",JSON.stringify(H(I.audit))===JSON.stringify(I.audit_pin));
  C("prior_source_pin",JSON.stringify(H(I.prior_source))===JSON.stringify(I.prior_source_pin));
  C("outer_donor_pin",JSON.stringify(H(I.outer_source))===JSON.stringify(I.outer_pin));
  C("one_public",([...I.source.matchAll(/^theorem /gm)]).length===1);
  C("one_full_audit",([...I.audit.matchAll(/^example/gm)]).length===1);
  C("raw_full_type_equality",sr===ar);
  C("trim_full_type_equality",sr.trim()===I.type&&ar.trim()===I.type);
  C("ten_original_caller_names",I.audit.includes("k W d hk hc hW h0 h1 h2 h3"));
  C("only_time_guard_strengthened",I.type.includes("(hk : 4 ≤ k)")&&I.type.includes("(hW : 5 ≤ W)"));
  let inverse=I.type;for(const p of [...I.type_replacements].reverse()){C("unique_type_inverse_"+checks.length,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}
  C("complete_prior_type_recovered",inverse===I.prior_type);
  C("prior_public_endpoint_actual",I.prior_source.includes("theorem "+I.prior_endpoint_short+"\n"));
  for(const n of ["NgCell","ng_cell","same_canonical_columns","actual_predecessor"])C("exact_donor_"+n,decl(I.source,n)===decl(I.prior_source,n));
  C("exact_outer_helper",decl(I.source,"growing_outer_at_most_ten")===decl(I.outer_source,"growing_outer_at_most_ten"));
  C("eleven_private_declarations",([...I.source.matchAll(/^private (?:def|theorem) /gm)]).length===11);
  C("imports_exact",JSON.stringify([...I.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(I.imports));
  C("public_supplier_called_once",I.source.split(I.prior_module.split(".").at(-1)+"."+I.prior_endpoint_short).length===2);
  C("same_prior_callers",I.source.includes("k W d (by omega) hc hW h0 h1 h2 h3"));
  C("old_ng_alternative_retained",I.source.includes("exact Or.inl hngProfile"));
  C("canonical_fourth_time",I.type.includes("Canonical (orbit 196 (k-4)) e L"));
  C("same_complete_column_join",I.type.includes("nextColumns (columnSum e L) L i = columnSum c L i"));
  C("same_width_nongrowth",I.type.includes("carry (columnSum e L) L = 0")&&I.type.includes("nextWidth (columnSum e L) L = L"));
  C("actual_low_four_bit",I.type.includes("w = carry (columnSum e L) 4"));
  C("retained_wrap_order",I.type.includes("w ≤ 1 ∧ w ≤ z")&&I.type.includes("4+5*w"));
  C("lower_cut_array",I.type.includes("[0, 0, 1, z, w]"));
  C("reflected_cut_array",I.type.includes("[0, 1, z, 0, 1-z]"));
  C("positive_time_from_original",I.source.includes("actual_eleven_affine_predecessor (k-3) L z c")&&I.source.includes("have htime4 : k-3-1 = k-4 := by omega"));
  C("width_four_reflection",I.source.includes("change columnSum d 4 0 = columnSum d 4 3 at hs"));
  C("typed_outer_low_identity",I.source.includes("have ht : carry p 1 = p 0 / 10 := by"));
  C("explicit_wrap_nine",decl(I.source,"ng_nine_with_wrap").includes("have hx : x = 9 := by omega"));
  const tokens=I.source.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[];
  C("no_holes_or_new_axioms",!["sorry","admit","axiom","native_decide","unsafe"].some(x=>tokens.includes(x)));
  C("no_by_contra",!tokens.includes("by_contra"));
  C("fixed_resource_options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>I.source.includes("set_option "+x)&&I.audit.includes("set_option "+x)));
  C("source_print_inside_namespace",I.source.indexOf("#print axioms "+I.endpoint)<I.source.indexOf("\nend "+I.module));
  C("same_full_print_commands",JSON.stringify([...I.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify([I.endpoint])&&JSON.stringify([...I.audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify([I.endpoint]));
  C("scalar_check_scope",I.scalar_result.assignments===532&&I.scalar_result.failures.length===0&&I.scalar_result.cases.length===4);
  C("all_three_fourth_cases",JSON.stringify(I.scalar_result.cases[3].antecedents)===JSON.stringify([{x:4,a:0,b:1,z:0},{x:4,a:0,b:0,z:1},{x:9,a:1,b:0,z:1}]));
  return {schema:"p196-r134-fourth-predecessor-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,scalar_assignments_separately_counted:532};
}
function runAuthorChecks(inputs){return verifyFourthSource(inputs,hashText);}
