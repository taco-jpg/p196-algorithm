"use strict";
const H=(()=>{
function utf8(s){const out=new Uint8Array(s.length*3);let p=0;for(const c of s){let n=c.codePointAt(0);if(n<128)out[p++]=n;else if(n<2048){out[p++]=192|(n>>6);out[p++]=128|(n&63);}else if(n<65536){out[p++]=224|(n>>12);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}else{out[p++]=240|(n>>18);out[p++]=128|((n>>12)&63);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}}return out.slice(0,p);}
function padded(s){const bits=s.length*8,a=new Uint8Array(Math.ceil((s.length+9)/64)*64);a.set(s);a[s.length]=128;const hi=Math.floor(bits/4294967296),lo=bits>>>0;for(let i=0;i<4;i++){a[a.length-8+i]=(hi>>>((3-i)*8))&255;a[a.length-4+i]=(lo>>>((3-i)*8))&255;}return a;}
function hex(x){return (x>>>0).toString(16).padStart(8,'0');}
function sha256(s){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(s);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<64;j++){let x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}let [aa,b,c,d,e,f,g,h]=H;for(let j=0;j<64;j++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[j]+w[j])|0,t2=((rr(aa,2)^rr(aa,13)^rr(aa,22))+((aa&b)^(aa&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=aa;aa=(t1+t2)|0;}const z=[aa,b,c,d,e,f,g,h];for(let j=0;j<8;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function sha1(s){const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],a=padded(s),rl=(x,n)=>(x<<n)|(x>>>(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<80;j++)w[j]=rl(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let [aa,b,c,d,e]=H;for(let j=0;j<80;j++){const f=j<20?((b&c)|(~b&d)):j<40?(b^c^d):j<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rl(aa,5)+f+e+k+w[j])|0;e=d;d=c;c=rl(b,30);b=aa;aa=t;}const z=[aa,b,c,d,e];for(let j=0;j<5;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function identity(s){const n=s.length,h=utf8('blob '+n+'\0'),full=new Uint8Array(h.length+n);full.set(h);full.set(s,h.length);return {bytes:n,sha256:sha256(s),git_blob:sha1(full)};}
function pin(s){return identity(utf8(s));}
return {utf8,sha256,sha1,identity,pin};
})();
const U=(()=>{
function decode(b){let s="";for(let i=0;i<b.length;){let c=b[i++],n;if(c<128)n=c;else if(c<224)n=((c&31)<<6)|(b[i++]&63);else if(c<240)n=((c&15)<<12)|((b[i++]&63)<<6)|(b[i++]&63);else n=((c&7)<<18)|((b[i++]&63)<<12)|((b[i++]&63)<<6)|(b[i++]&63);s+=String.fromCodePoint(n);}return s;}
function apply(raw,spans,H){const old=H.utf8(raw);let c=0;const parts=[];for(const p of spans){const a=H.utf8(p.before),b=H.utf8(p.after);if(p.offset<c||p.offset+a.length>old.length||decode(old.slice(p.offset,p.offset+a.length))!==p.before)throw Error("span preimage");parts.push(old.slice(c,p.offset),b);c=p.offset+a.length;}parts.push(old.slice(c));const out=new Uint8Array(parts.reduce((n,b)=>n+b.length,0));let pos=0;for(const b of parts){out.set(b,pos);pos+=b.length;}return decode(out);}
function inverse(spans,H){let d=0;return spans.map(p=>{const v={offset:p.offset+d,before:p.after,after:p.before};d+=H.utf8(p.after).length-H.utf8(p.before).length;return v;});}
function diff(a,b,H){if(a===b)return [];const x=a.match(/[^\n]*\n|[^\n]+$/g)||[],y=b.match(/[^\n]*\n|[^\n]+$/g)||[];if(x.length!==y.length)return [{offset:0,before:a,after:b}];let i=0,o=0;const spans=[];while(i<x.length){if(x[i]===y[i]){o+=H.utf8(x[i]).length;i++;continue;}const start=o,aa=[],bb=[];while(i<x.length&&x[i]!==y[i]){aa.push(x[i]);bb.push(y[i]);o+=H.utf8(x[i]).length;i++;}spans.push({offset:start,before:aa.join(""),after:bb.join("")});}return spans;}
function declarations(raw){const re=/^(?:async\s+)?(def|class)\s+([A-Za-z_]\w*)\b/gm,ms=[...raw.matchAll(re)];return ms.map((m,i)=>({name:m[1]+":"+m[2],body:raw.slice(m.index,i+1<ms.length?ms[i+1].index:raw.length)}));}
return {decode,apply,inverse,diff,declarations};
})();

return async function runTests(api,input,retainedPositive=null,checkpoint=async()=>{}) {
  const checks=[],cases=[];let positive=null,boundPositive=null;
  function need(ok,name){checks.push({name,pass:!!ok});if(!ok)throw new Error(name);}
  function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function clone(x){return JSON.parse(JSON.stringify(x));}
  function enc(x){return JSON.stringify(x,null,2)+"\n";}
  async function caseRun(name,fn){
    const start=checks.length;await fn();cases.push({name,checks:checks.length-start,passed:true});
    await checkpoint({name,passed:true,case_count:cases.length,check_count:checks.length});
  }
  const oldDocs=JSON.parse(input.docs),oldNorm=JSON.parse(input.normalized),
    values=JSON.parse(input.values),contract=JSON.parse(input.contract);
  const fields=contract.allowed_value_substitutions.map(x=>x.field);
  const beforeDoc=oldDocs.files[3].after.complete_utf8;
  const fieldInput=change=>{const q=clone(values);change(q);return {...input,values:enc(q)};};
  async function reject(name,q,fragment){
    await caseRun(name,async()=>{
      let error=null;try{api.transform(q);}catch(e){error=String(e);}
      need(error!==null && error.includes(fragment),"expected exact failure: "+name);
    });
  }
  await caseRun("fixed source policy is immutable",async()=>{
    need(Object.isFrozen(api.policy)&&Object.isFrozen(api.policy.fixed_inputs),"fixed policy objects frozen");
    need(Object.values(api.policy.fixed_inputs).every(Object.isFrozen),"all source identity triples frozen");
    need(Object.isFrozen(api.policy.fields),"field list frozen");
    let blocked=0;
    try{api.policy.fixed_inputs.docs.bytes=0;}catch(e){blocked++;}
    try{api.policy.fields[0]="replacement";}catch(e){blocked++;}
    need(blocked===2,"caller cannot mutate fixed subject or field scope");
    need(api.policy.fixed_inputs.docs.git_blob===H.pin(input.docs).git_blob,"fixed subject preserved");
  });
  await caseRun("all fourteen fields and fixed JSON facts",async()=>{
    positive=retainedPositive===null?api.transform(input):retainedPositive;
    need(positive.status==="DATA_DERIVED_COMBINED_CARRIER_UNBOUND","unbound output status");
    const doc=positive.document.complete_utf8;
    const block=s=>{const marker=String.fromCharCode(96).repeat(3),
      a=s.indexOf(marker+"json\n"),b=s.indexOf("\n"+marker,a+8);
      need(a>=0&&b>a,"native JSON block present");return JSON.parse(s.slice(a+8,b));};
    const expected=block(beforeDoc);for(const f of fields)expected[f]=values.values[f];
    need(equal(block(doc),expected),"exact values and unchanged remaining native facts");
    need(equal(H.pin(doc),positive.document.identity),"full document identity");
    need(positive.binding_boundary.real_native_acceptance_checked_here===false,"no invented native acceptance");
  });
  await caseRun("four carrier strings and 27 downstream offsets",async()=>{
    const now=JSON.parse(positive.docs32_correspondence.complete_utf8),r=now.files[3],old=oldDocs.files[3];
    const a=r.after.complete_utf8,p=r.source_to_current[0].new;
    need(a.startsWith(p)&&p===r.inverse_content_edits[0].old&&p===r.source_change_spans[0].after,"four string consistency");
    const delta=H.utf8(a).length-H.utf8(old.after.complete_utf8).length;
    need(delta!==a.length-old.after.complete_utf8.length,"fixture exercises distinct UTF-8/UTF-16 lengths");
    for(let j=0;j<28;j++){
      need(r.source_to_current[j].offset===old.source_to_current[j].offset,"forward offset preserved "+j);
      need(r.inverse_content_edits[j].offset===old.inverse_content_edits[j].offset+(j?delta:0),"inverse offset shifted "+j);
      need(r.source_change_spans[j].after_offset_utf8===old.source_change_spans[j].after_offset_utf8+(j?delta:0),"after offset shifted "+j);
    }
    need(r.source_change_spans[0].after_bytes===H.utf8(p).length,"updated prefix byte length");
    for(let j=0;j<16;j++)if(j!==3)need(equal(now.files[j],oldDocs.files[j]),"unrelated carrier row "+j);
    for(const k of Object.keys(oldDocs))if(k!=="files")need(equal(now[k],oldDocs[k]),"carrier root metadata "+k);
  });
  await caseRun("all complete pairs independently invert",async()=>{
    const e=JSON.parse(positive.evidence.complete_utf8);
    need(e.whole_pairs.length===4,"four complete pairs");
    for(const p of e.whole_pairs){
      need(equal(H.pin(p.before.complete_utf8),p.before.identity),"before identity "+p.path);
      need(equal(H.pin(p.after.complete_utf8),p.after.identity),"after identity "+p.path);
      need(U.apply(p.before.complete_utf8,p.forward,H)===p.after.complete_utf8,"independent forward "+p.path);
      need(U.apply(p.after.complete_utf8,p.inverse,H)===p.before.complete_utf8,"independent inverse "+p.path);
    }
    need(e.whole_pairs[0].forward.length===14,"fourteen exact null replacements");
    need(e.whole_pairs[1].forward.length===28,"all original document spans preserved");
    need(e.carrier_prefix_patch.whole_carrier_read_or_reconstructed_here===false,"large carrier not reconstructed");
    need(e.carrier_prefix_patch.original_source_rows_touched===false,"C30 source rows not touched");
  });
  await caseRun("normalized prefix, historical rows and source-unbound gate",async()=>{
    const n=JSON.parse(positive.docs32_normalized.complete_utf8),d=JSON.parse(positive.docs32_correspondence.complete_utf8);
    need(n.components[0].source===null,"unbound combined carrier cannot be passed to worker");
    need(n.components[0].entries[3].source_correspondence.identity===null,"unbound current row source");
    need(equal(n.components[0].entries[3].source_change_spans,d.files[3].source_change_spans),"normalized prefix and offsets exact");
    need(n.components[0].entries[3].source_correspondence.complete_literal_readback===false,"no fabricated server readback");
    for(let j=0;j<16;j++)if(j!==3)need(equal(n.components[0].entries[j],oldNorm.components[0].entries[j]),"historical normalized row "+j);
    for(const k of Object.keys(oldNorm))if(k!=="components")need(equal(n[k],oldNorm[k]),"normalized root metadata "+k);
  });
  await caseRun("prefix-only update preserves a symbolic complete suffix",async()=>{
    const e=JSON.parse(positive.evidence.complete_utf8),p=e.carrier_prefix_patch;
    const prefix=root=>{const v=clone(root);v.archive139_source_index=null;const r=enc(v),
      tail='  "archive139_source_index": null\n}\n';return r.slice(0,-tail.length)+'  "archive139_source_index": ';};
    const oldPrefix=prefix(oldDocs),newPrefix=prefix(JSON.parse(positive.docs32_correspondence.complete_utf8));
    const suffix='{"fixture_only":true,"unchanged_source_rows":["中国","tail"]}\n}\n';
    const transformed=U.apply(oldPrefix+suffix,e.whole_pairs[2].forward,H);
    need(transformed===newPrefix+suffix,"exact arbitrary suffix survives forward");
    need(U.apply(transformed,e.whole_pairs[2].inverse,H)===oldPrefix+suffix,"exact arbitrary suffix survives inverse");
    need(equal(H.pin(oldPrefix),p.before_prefix_identity)&&equal(H.pin(newPrefix),p.after_prefix_identity),"small prefix identities");
    need(p.exact_retained_suffix.bytes+p.exact_retained_suffix.offset_utf8===p.base_whole_carrier.bytes,"full old byte coverage");
    need(p.exact_retained_suffix.bytes+p.exact_retained_suffix.destination_offset_utf8===positive.capacity.required_combined_bytes,"full new byte coverage");
  });

  await reject("unbound real input template",{...input,values:api.inputTemplate()},"nonempty original object");
  await reject("missing field",fieldInput(v=>delete v.values.full_execution),"Exactly fourteen named");
  await reject("extra field",fieldInput(v=>v.values.extra={fixture:true}),"Exactly fourteen named");
  await reject("scalar field",fieldInput(v=>v.values.full_execution="fake success"),"nonempty original object");
  await reject("empty field",fieldInput(v=>v.values.full_execution={}),"nonempty original object");
  await reject("changed docs source",{...input,docs:input.docs.replace('"schema"','"schemb"')},"complete fixed input differs");
  await reject("changed normalized source",{...input,normalized:input.normalized.replace('"entries"','"entries_changed"')},"normalized:");
  await reject("changed substitution contract",{...input,contract:input.contract.replace('"value_offset_utf8": '+contract.allowed_value_substitutions[0].value_offset_utf8,'"value_offset_utf8": '+(contract.allowed_value_substitutions[0].value_offset_utf8+1))},"complete fixed input differs");
  await reject("changed fixed envelope",{...input,partition:input.partition.replace('"unchanged_C30_envelope_bytes": 13583662','"unchanged_C30_envelope_bytes": 13583661')},"complete fixed input differs");
  await reject("duplicate input key",{...input,values:input.values.replace('  "schema":','  "schema": "discarded",\n  "schema":')},"Canonical JSON input required");
  await reject("nonfinite parsed value",{...input,values:input.values.replace('"ordinal": 1,','"ordinal": 1e309,')},"Nonfinite value");
  await reject("depth bound",fieldInput(v=>{let x={leaf:true};for(let i=0;i<34;i++)x={nested:x};v.values.full_execution=x;}),"depth/node bound");
  await reject("value byte bound",{...input,values:"x".repeat(1048577)},"bounded string required");
  await reject("complete docs carrier capacity",fieldInput(v=>v.values.full_execution={fixture_only:true,payload:"x".repeat(600000)}),"exceeds unchanged16MiB");
  await reject("incomplete carrier identity",{...input,combined_carrier:{bytes:positive.capacity.required_combined_bytes}},"Exact whole-carrier identity");
  await reject("incorrect carrier byte count",{...input,combined_carrier:{bytes:1,sha256:"a".repeat(64),git_blob:"b".repeat(40)}},"wrong exact serialized byte count");
  await caseRun("externally supplied identity remains unverified",async()=>{
    const fake={bytes:positive.capacity.required_combined_bytes,sha256:"a".repeat(64),git_blob:"b".repeat(40)};
    boundPositive=api.transform({...input,combined_carrier:fake});
    const n=JSON.parse(boundPositive.docs32_normalized.complete_utf8);
    need(equal(n.components[0].source,fake),"exact external carrier descriptor copied");
    need(equal(n.components[0].entries[3].source_correspondence.identity,fake),"exact row carrier descriptor copied");
    need(n.components[0].entries[3].source_correspondence.complete_literal_readback===false,"supplied identity is not server readback");
    need(boundPositive.binding_boundary.whole_combined_carrier_readback_checked_here===false,"no whole-hosting assertion");
    need(boundPositive.binding_boundary.actual_Root_approval===null&&boundPositive.binding_boundary.actual_adoption===null,"no approval or adoption");
    need(boundPositive.document.complete_utf8===positive.document.complete_utf8&&
      boundPositive.docs32_correspondence.complete_utf8===positive.docs32_correspondence.complete_utf8,"external identity does not alter document bytes");
  });
  return {schema:"p196.docs32.binder.synthetic-checks.v1",status:"SYNTHETIC_DATA_FIXTURES_PASSED",
    cases,case_count:cases.length,checks,check_count:checks.length,
    source_input_identities:Object.fromEntries(["docs","normalized","contract","partition","values"].map(k=>[k,H.pin(input[k])])),
    positive_outputs:{document:positive.document.identity,correspondence:positive.docs32_correspondence.identity,
      normalized:positive.docs32_normalized.identity,evidence:positive.evidence.identity},
    external_identity_fixture_outputs:{normalized:boundPositive.docs32_normalized.identity,evidence:boundPositive.evidence.identity},
    reused_exact_prior_positive_execution:retainedPositive!==null,
    fixture_carrier_identity_is_not_real:true,real_runtime_fields_bound:0,
    native_or_worker_execution:false,canonical_write:false,original_acquisition:false,ref_mutation:false};
};
