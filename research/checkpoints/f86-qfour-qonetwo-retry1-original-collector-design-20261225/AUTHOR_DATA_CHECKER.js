"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}





"use strict";
/* Pure DATA path/pin-loop regression. No archived code, Python, Lean, helper,
   model, network or filesystem execution. Exported paths are derived from the
   authenticated native bootstrap map and the frozen workflow omission rule.
   Virtual digest values stand for already-bound row identities, not acquired
   archive bytes. The eventual collector still hashes every present raw body. */
function verifyOmittedPinRegression(input) {
  const checks=[];
  function check(name,value){checks.push({check:name,passed:!!value});if(!value)throw Error(name);}
  const pins=input.pins,target=input.target,workflow=input.workflow;
  const expected=Object.fromEntries(target.bootstrap_files.map(r=>[r.path,r]));
  check("1774 unique authenticated bootstrap rows",Object.keys(expected).length===1774&&target.bootstrap_files.length===1774);
  check("frozen workflow excludes non-target historical objects",workflow.includes("if path.suffix=='.olean' and name not in allowed_objects:\n                  omitted.append({'path':name,'reason':'not_the_new_object'})\n                  return"));
  const exported=target.bootstrap_files.filter(r=>!r.path.endsWith(".olean")).map(r=>r.path);
  const omitted=target.expected_omissions;
  check("exact exported and omitted sets",exported.length===1773&&omitted.length===1
    &&target.bootstrap_files.filter(r=>r.path.endsWith(".olean")).map(r=>r.path).join("\n")===omitted.map(r=>r.packet_path).join("\n"));
  const virtual=Object.fromEntries(exported.map(path=>[target.bootstrap_prefix+path,expected[path].sha256]));
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  function oldLoop() {
    let readCount=0;
    for(const [path,sha] of Object.entries(pins.files)){
      if(!own(expected,path)||expected[path].sha256!==sha)throw Error("IMMUTABLE_PIN");
      const key=target.bootstrap_prefix+path;
      if(!own(virtual,key)){const e=new Error("KEY_ERROR");e.path=path;e.readCount=readCount;throw e;}
      if(virtual[key]!==sha)throw Error("BODY_PIN");
      readCount++;
    }
    return readCount;
  }
  let oldFailure=null;
  try{oldLoop();}catch(e){oldFailure={kind:e.message,path:e.path,prior_present_reads:e.readCount};}
  check("original loop necessarily fails on the sole omitted object",oldFailure?.kind==="KEY_ERROR"&&oldFailure.path===omitted[0].packet_path);
  function correctedLoop(pinMap,rows,available,omissions) {
    const omittedPaths=new Set(omissions.map(r=>r.packet_path));
    const omittedBy=Object.fromEntries(omissions.map(r=>[r.packet_path,r]));
    const keys=Object.keys(pinMap).sort(),rowKeys=Object.keys(rows).filter(k=>k!=="gate_pins.json").sort();
    if(JSON.stringify(keys)!==JSON.stringify(rowKeys)||[...omittedPaths].some(k=>!own(pinMap,k)))throw Error("PIN_ROW_SET");
    let immutable=0,reads=0,absent=0;
    for(const [path,sha] of Object.entries(pinMap)){
      if(!own(rows,path)||rows[path].sha256!==sha)throw Error("IMMUTABLE_PIN");
      immutable++;
      const key=target.bootstrap_prefix+path;
      if(omittedPaths.has(path)){
        const row=rows[path],omission=omittedBy[path],provider=omission.original_provider;
        if(omission.export_path!==key||own(available,key)
          ||row.sha256!==provider.sha256||provider.sha256!==sha
          ||row.git_blob_sha1!==provider.git_blob||row.bytes!==provider.bytes
          ||parseInt(row.mode.slice(-3),8)!==provider.original_mode)throw Error("OMISSION_AUTHORITY");
        absent++;
      }else{
        if(!own(available,key))throw Error("UNEXPECTED_ABSENCE");
        if(available[key]!==sha)throw Error("BODY_PIN");
        reads++;
      }
    }
    if(keys.length!==1773||reads!==1772||absent!==1)throw Error("CARDINALITY");
    return {immutable_pin_checks:immutable,present_virtual_digest_reads:reads,omitted_authority_checks:absent};
  }
  const success=correctedLoop(pins.files,expected,virtual,omitted);
  check("corrected loop checks all1773 pins and reads exactly1772 present identities",success.immutable_pin_checks===1773&&success.present_virtual_digest_reads===1772&&success.omitted_authority_checks===1);
  function reject(name,fn,wanted){let found=null;try{fn();}catch(e){found=e.message;}check(name,found===wanted);}
  const missing=exported.find(p=>p!=="gate_pins.json"),missingKey=target.bootstrap_prefix+missing;
  reject("an additional missing present body is rejected",()=>{const x={...virtual};delete x[missingKey];correctedLoop(pins.files,expected,x,omitted);},"UNEXPECTED_ABSENCE");
  reject("a present body digest mismatch is rejected",()=>correctedLoop(pins.files,expected,{...virtual,[missingKey]:"0".repeat(64)},omitted),"BODY_PIN");
  reject("a pin inconsistent with its authenticated row is rejected",()=>correctedLoop({...pins.files,[missing]:"0".repeat(64)},expected,virtual,omitted),"IMMUTABLE_PIN");
  reject("an omitted provider digest mismatch is rejected",()=>{const x=JSON.parse(JSON.stringify(omitted));x[0].original_provider.sha256="0".repeat(64);correctedLoop(pins.files,expected,virtual,x);},"OMISSION_AUTHORITY");
  reject("an omitted provider mode mismatch is rejected",()=>{const x=JSON.parse(JSON.stringify(omitted));x[0].original_provider.original_mode=0;correctedLoop(pins.files,expected,virtual,x);},"OMISSION_AUTHORITY");
  reject("an allegedly omitted object unexpectedly present is rejected",()=>correctedLoop(pins.files,expected,{...virtual,[omitted[0].export_path]:omitted[0].original_provider.sha256},omitted),"OMISSION_AUTHORITY");
  reject("a changed omission export path is rejected",()=>{const x=JSON.parse(JSON.stringify(omitted));x[0].export_path+="x";correctedLoop(pins.files,expected,virtual,x);},"OMISSION_AUTHORITY");
  reject("an extra operative pin is rejected",()=>correctedLoop({...pins.files,unexpected:"0".repeat(64)},expected,virtual,omitted),"PIN_ROW_SET");
  return {schema:1,status:"PASS_TRANSLATED_DATA_PIN_LOOP_REGRESSION",checks,passed:checks.length,
    original_failure:oldFailure,corrected:success,exported_bootstrap_entries:exported.length,
    omitted_path:omitted[0].packet_path,authority:omitted[0].original_provider,
    qualification:"This executes only a translated DATA path/digest-map loop over authenticated frozen metadata. No archive has been acquired or inflated, and no raw archive hash is claimed.",
    execution:{pure_JavaScript_DATA:1,Python:0,collector:0,original_artifact:0,job_log:0,Lean:0,checker:0,project_helper:0,finite_mathematical_model:0,refs:0}};
}

function verifyQFourQOneTwoCollector(input) {
  const files = input.files, records = [];
  function check(name,value) { records.push({check:name,passed:!!value}); if (!value) { const error = new Error(name); error.records = records; throw error; } }
  function read(name) { check("complete_current_body:"+name,typeof files[name]==="string"); return files[name]; }
  function json(name) { return JSON.parse(read(name)); }
  function same(a,b) { return canon(a)===canon(b); }
  function part(source,name) {
    const start=source.indexOf("\ndef "+name+"(");
    check("definition_present:"+name,start>=0);
    const rest=source.slice(start+1);
    const match=/\n(?:def |class |if __name__)/.exec(rest);
    return match?rest.slice(0,match.index):rest;
  }
  const cfg=json("INPUTS.json"),target=json("TARGET_BINDINGS.json"),code=read("collect_original.py"),workflow=read("WORKFLOW.yml");
  const baseline=read("prior/eight16/collect_original.py"),baseCfg=json("prior/eight16/INPUTS.json"),baseReview=json("prior/eight16/INDEPENDENT_CONTROL_REVIEW.json");
  check("current_disabled",cfg.enabled===false);
  check("current_schema",cfg.schema==="p196-qfour-qonetwo-r1-original-data-collector-v1");
  check("exact_current_route",cfg.proposed_branch==="research/f86-qfour-qonetwo-retry1-original-data-20261225"
    &&cfg.workflow===".github/workflows/research-f86-qfour-qonetwo-retry1-original-data-20261225.yml"
    &&cfg.packet_root==="research/checkpoints/f86-qfour-qonetwo-retry1-original-collector-design-20261225");
  check("current_approval_pending",json("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
  check("two_field_review_descriptor",same(Object.keys(cfg.review).sort(),["file","sha256"])&&cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"
    &&cfg.review.sha256===pins(files[cfg.review.file]).sha256);
  check("exact_original_identity",cfg.original.run_id===51960905267&&cfg.original.job_id===160653707097
    &&cfg.original.attempt===1&&cfg.original.artifact_id===17916748435&&cfg.original.workflow_id===469247729
    &&cfg.original.head==="beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"
    &&cfg.original.branch==="research/f86-eight17-qfour-qonetwo-retry1-native-20261225"
    &&cfg.original.artifact_name==="f86-eight17-qfour-qonetwo-retry1-51960905267-1");
  check("observed_outer_only",same(cfg.original.outer,{bytes:26098133,sha256:"e44f20ac2ab952157f44d915ff869ef72ed31900c9bfffbb58c7558a8078005c"})
    &&cfg.original.inner_expected===null);
  check("all_unknown_fields_honest",same(cfg.unknown_before_acquisition,{inner_identity:null,member_inventory:null,stage_seconds:null,stage_log_identities:null,new_object_identities:null,console_projection:null})
    &&same(target.unknown_original_identity_fields,cfg.unknown_before_acquisition));
  check("one_artifact_zero_log_no_retry",same(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false})
    &&same(cfg.root_counters,{new_artifact_requests_before_collector:0,new_joblog_requests_before_collector:1,new_joblog_requests_by_collector:0}));
  check("same_bounded_DATA_limits",same(cfg.bounds,baseCfg.bounds));
  check("same_DATA_activation_contract",same(cfg.activation,baseCfg.activation));
  check("no_new_source_model_native_claim",cfg.scope_exclusions.prior_native_or_model_reexecution===false
    &&cfg.scope_exclusions.prior_QFour_failed_original==="OUTSIDE_SCOPE_LOG1_ART0"
    &&cfg.scope_exclusions.all_joblog_endpoints==="FORBIDDEN_INCLUDING_SELECTED_ORIGINAL");
  check("primary_genuine_review",baseReview.status==="PASS_EIGHT16_CHAIN_R1_ORIGINAL_DATA_COLLECTOR_INACTIVE"
    &&baseReview.candidate.commit==="f604a771cdd01f7ce6612ee206e2bfff56aed695"
    &&baseReview.approved_code_sha256["collect_original.py"]===pins(baseline).sha256);
  const oldTwoReview=json("prior/twenty_nineteen/INDEPENDENT_CONTROL_REVIEW.json");
  check("genuine_two_target_omission_reference",oldTwoReview.status==="PASS_TWENTY_NINETEEN44_ORIGINAL_DATA_COLLECTOR_INACTIVE"
    &&oldTwoReview.candidate.commit==="ca0c12aaf4cadace57d3aedefdefd4b48b63c253"
    &&oldTwoReview.approved_code_sha256["collect_original.py"]===pins(read("prior/twenty_nineteen/collect_original.py")).sha256);
  const delta=json("SOURCE_DELTA.json");
  check("complete_source_delta_pins",same(delta.baseline,{file:"prior/eight16/collect_original.py",...pins(baseline)})
    &&same(delta.current,pins(code))&&delta.groups.length===47);
  let current=baseline;
  for(const [i,g] of delta.groups.entries()) {
    check("source_forward_before_"+i,same(pins(current),g.whole_before));
    const offsets=[];for(let at=current.indexOf(g.before);at>=0;at=current.indexOf(g.before,at+g.before.length)) offsets.push(at);
    check("source_exact_occurrences_"+i,g.before.length>0&&offsets.length===g.count&&g.edits.length===g.count
      &&offsets.every((x,j)=>x===g.edits[j].offset_before&&g.edits[j].offset_after===x+j*(g.after.length-g.before.length)));
    current=current.split(g.before).join(g.after);
    check("source_forward_after_"+i,same(pins(current),g.whole_after));
  }
  check("whole_forward_source_exact",current===code);
  for(const [i,g] of [...delta.groups].reverse().entries()) {
    for(const e of [...g.edits].reverse()) {
      check("source_inverse_span_"+i+"_"+e.offset_after,current.slice(e.offset_after,e.offset_after+g.after.length)===g.after);
      current=current.slice(0,e.offset_after)+g.before+current.slice(e.offset_after+g.after.length);
    }
    check("source_inverse_digest_"+i,same(pins(current),g.whole_before));
  }
  check("whole_inverse_source_exact",current===baseline);
  const wd=json("WORKFLOW_DELTA.json");current=read("prior/eight16/WORKFLOW.yml");
  check("workflow_two_bounded_groups",wd.groups.length===2);
  for(const [i,g] of wd.groups.entries()) {
    check("workflow_forward_before_"+i,same(pins(current),g.whole_before)&&(current.split(g.before).length-1)===g.count);
    current=current.split(g.before).join(g.after);
    check("workflow_forward_after_"+i,same(pins(current),g.whole_after));
  }
  check("whole_workflow_forward",current===workflow);
  for(const g of [...wd.groups].reverse()) current=current.split(g.after).join(g.before);
  check("whole_workflow_inverse",current===files["prior/eight16/WORKFLOW.yml"]);
  const currentImports=code.split("\n").filter(x=>/^import |^from /.test(x));
  check("unchanged_restricted_imports",same(currentImports,baseline.split("\n").filter(x=>/^import |^from /.test(x))));
  check("no_process_or_dynamic_execution_calls",!/\b(?:eval|exec|compile|__import__)\s*\(|\bsubprocess\.|\bos\.(?:system|popen|spawn\w*|exec\w*|fork)\s*\(/.test(code));
  for(const name of ["digest","identity","unique_pairs","decode_json","json_bytes","canonical_json","safe_name","read_regular","git_tree_sha","git_subtree_from_files","acquire_metadata","archive_inventory","bounded_member","runtime_guard","verify_missing_original_log"]) {
    check("unchanged_reviewed_DATA_function:"+name,part(code,name)===part(baseline,name));
  }
  const missing=part(code,"verify_missing_original_log");
  check("spent_log_never_reconstructed",missing.includes('record["original_log_bytes_received"] is False')
    &&missing.includes('record["retry_permitted"] is False')&&missing.includes('"projection_verified": False'));
  const vf=part(code,"verify_archive"),stage=part(code,"stage_original_selection"),recover=part(code,"recover_staged_selection"),main=part(code,"main"),publish=part(code,"publish_custody");
  check("outer_to_inner_identity_order",vf.indexOf('identity("whole original outer archive"')<vf.indexOf('zipfile.ZipFile')
    &&vf.includes('set(entries) == {target["inner_member"]}')&&vf.includes('cfg["original"]["inner_expected"] is None')
    &&vf.indexOf('(out / "ORIGINAL_INNER.zip").write_bytes(inner_raw)')<vf.indexOf('export = decode_json(export_raw)'));
  check("physical_guards_before_selected_staging",vf.indexOf('stage_original_selection(target, files, modes, rows, out)')>vf.indexOf('body = bounded_member')
    &&vf.indexOf('stage_original_selection(target, files, modes, rows, out)')<vf.indexOf('export = decode_json(export_raw)'));
  check("staging_numbered_not_archive_extraction",stage.includes('"STAGED_ORIGINALS/member_%05d.bin" % index')
    &&stage.includes('destination.open("xb")')&&stage.includes("os.fsync")&&!/\bextract(?:all)?\(/.test(code));
  check("staged_missing_and_modes_preserved",stage.includes('"missing_requested_members": sorted(requested - set(files))')
    &&stage.includes('"original_zip_mode": modes[name]')&&stage.includes('"semantic_checks_started_when_staged": False'));
  check("staging_full_crc_sha_git_readback",recover.includes('("bytes", "sha256", "git_blob_sha1", "crc32")')
    &&recover.includes('row["staged_path"] == expected_path')&&recover.includes('STAGED_ORIGINAL_BYTES_NOT_SEMANTIC_ACCEPTANCE'));
  check("semantic_failure_recovers_staged_without_promotion",main.includes('selected, staged = recover_staged_selection(out, cfg["bounds"])')
    &&main.includes('report["verification_error"]')&&main.includes('"FAILED_OR_INCOMPLETE_DATA_CUSTODY"')
    &&main.includes('if report["status"] == "PASS_ORIGINAL_SUCCESSFUL_CHAIN_ARCHIVE_CUSTODY_DATA_ONLY":\n            exit_code = 0'));
  check("raw_chunks_published_before_selected_and_receipts",publish.indexOf('publisher.add_chunks("raw_outer"')<publish.indexOf('publisher.add_chunks("raw_inner"')
    &&publish.indexOf('publisher.add_chunks("raw_inner"')<publish.indexOf('for path, body in sorted(selected.items())'));
  check("both_failure_authorities_always_preserved",publish.includes('("ORIGINAL_LOG_ACQUISITION_FAILURE.json", "ORIGINAL_TOOL_ERROR.json")'));
  check("exclusive_attempt_latch_before_original_request",code.indexOf('with latch.open("xb")')<code.indexOf('url = API + "/actions/artifacts/"')
    &&code.includes('NETWORK["original_artifact_requests"] == 0')&&code.includes('"automatic_retries": 0'));
  check("metadata_only_allowlist_and_no_log_route",code.includes('allowed_metadata = {"/actions/runs/" + str(ORIGINAL_RUN)')
    &&code.includes('"/actions/jobs/" + str(ORIGINAL_JOB)')&&code.includes('"/actions/artifacts/" + str(ORIGINAL_ARTIFACT)')
    &&!code.includes('"/logs"')&&!code.includes('"/git/refs"')&&!code.includes('"/git/ref/"'));
  check("detached_POSTs_only",code.includes('path in ("/git/blobs", "/git/trees", "/git/commits")'));
  check("source_ref_counter_stays_zero",code.includes('"ref_requests": 0')&&!/NETWORK\["ref_requests"\]\s*[\+]?=/.test(code));
  check("non_target_originals_hard_forbidden",code.includes("51949006588, 51935118968, 51934462967")&&code.includes("ORIGINAL_RUN not in FORBIDDEN_RUNS"));
  check("one_exact_original_run_constants",code.includes('ORIGINAL_RUN = 51960905267')&&code.includes('ORIGINAL_JOB = 160653707097')&&code.includes('ORIGINAL_ARTIFACT = 17916748435'));
  check("no_fake_unknown_original_hash",!code.includes("cfg[\"original\"][\"inner_expected\"][")&&code.includes('original["inner_expected"] is None'));
  check("strict_current_review_required_in_code",code.includes('review["schema"] == 1 and review["status"] == REQUIRED_REVIEW')
    &&code.includes('set(cfg["review"]) == {"file", "sha256"}')&&code.includes('review["approved_immutable_input_sha256"] == immutable'));
  check("same_20min_DATA_workflow",workflow.includes("timeout-minutes: 20")&&workflow.includes("contents: write")&&workflow.includes("actions: read"));
  check("workflow_current_schema_and_exact_parent",workflow.includes('PASS_QFOUR_QONETWO_RETRY1_46_ORIGINAL_DATA_COLLECTOR_INACTIVE')
    &&workflow.includes('parents[1:] == [review["candidate"]["commit"]]')&&workflow.includes('delta == expected'));
  check("workflow_current_route_only",workflow.includes(cfg.proposed_branch)&&workflow.includes(cfg.packet_root)
    &&!workflow.includes("eight16-chain-retry1")&&workflow.includes("if: always()"));
  const md=json("authority/PRE_INTAKE_METADATA.json"),r=json("authority/ROOT_ACTUAL_RUN.json"),jobs=json("authority/ROOT_ACTUAL_JOBS.json"),arts=json("authority/ROOT_ARTIFACT_METADATA.json");
  check("exact_terminal_DATA_projections",same(md.run,r)&&same(jobs,{jobs:[md.job]})&&same(arts,{artifacts:md.artifacts}));
  check("terminal_success_identity",r.id===cfg.original.run_id&&r.head_sha===cfg.original.head&&r.workflow_id===cfg.original.workflow_id
    &&r.run_attempt===1&&r.event==="push"&&r.status==="completed"&&r.conclusion==="success"
    &&jobs.jobs.length===1&&jobs.jobs[0].id===cfg.original.job_id&&jobs.jobs[0].run_id===r.id
    &&jobs.jobs[0].status==="completed"&&jobs.jobs[0].conclusion==="success");
  check("actual_nine_provider_steps",jobs.jobs[0].steps.length===9&&jobs.jobs[0].steps.every(s=>s.status==="completed"&&s.conclusion==="success")
    &&jobs.jobs[0].steps.some(s=>s.name==="Verify QFour then QOneTwo: two new modules and two complete endpoints"));
  check("exact_artifact_metadata_outer",arts.artifacts.length===1&&arts.artifacts[0].id===cfg.original.artifact_id
    &&arts.artifacts[0].size_in_bytes===cfg.original.outer.bytes&&arts.artifacts[0].digest==="sha256:"+cfg.original.outer.sha256
    &&arts.artifacts[0].workflow_run.id===r.id&&arts.artifacts[0].workflow_run.head_sha===r.head_sha&&arts.artifacts[0].expired===false);
  const failure=json("authority/ORIGINAL_LOG_ACQUISITION_FAILURE.json");
  check("actual_spent_log_failure",failure.run===r.id&&failure.job===cfg.original.job_id&&failure.head===r.head_sha
    &&failure.original_job_log_requests===1&&failure.original_log_bytes_received===false&&failure.original_archive_requests===0
    &&failure.retry_permitted===false&&failure.actual_tool_error.includes("Transport closed"));
  check("raw_tool_failure_retained",read("authority/ORIGINAL_TOOL_ERROR.json").includes("Transport closed"));
  for(const [kind,spec] of Object.entries(cfg.original.terminal_metadata_files)) check("terminal_projection_pin:"+kind,same(pins(files[spec.file]),{bytes:spec.bytes,sha256:spec.sha256,git_blob_sha1:spec.git_blob_sha1}));
  check("failure_record_pin",same(pins(files[cfg.original.root_joblog.failure_record.file]),{bytes:cfg.original.root_joblog.failure_record.bytes,sha256:cfg.original.root_joblog.failure_record.sha256,git_blob_sha1:cfg.original.root_joblog.failure_record.git_blob_sha1}));
  const np=json("native/gate_pins.json"),nc=json("native/INDEPENDENT_CONTROL_REVIEW.json"),nativeTree=json("native/ACTUAL_PACKET_TREE.json"),rawCommit=json("native/ACTUAL_RAW_COMMIT.json");
  check("exact_native_scope",same(target.scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6})&&same(np.new_scope,target.scope)&&same(nc.approved_scope,target.scope));
  check("exact_native_limits",same(target.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&same(np.limits,target.limits)&&same(nc.approved_limits,target.limits));
  check("exact_native_original_head_and_genuine_control_parent",rawCommit.sha===cfg.original.head&&rawCommit.parents.length===1&&rawCommit.parents[0].sha==="2668a7b9c6dc92b491b19c75b635c896722d2341"
    &&rawCommit.tree.sha===cfg.publication.parent_tree);
  check("exact_active_native_pins",np.enabled===true&&np.native_task_fence===3&&pins(files["native/gate_pins.json"]).sha256===target.pins_sha256);
  check("actual_control_review_identity",pins(files["native/INDEPENDENT_CONTROL_REVIEW.json"]).sha256===target.control_review.sha256
    &&nc.status===target.control_review.status&&nc.status==="PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE"
    &&same(np.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:target.control_review.sha256}));
  const imm=Object.fromEntries(Object.entries(np.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"));
  check("all1772_genuine_native_approvals",Object.keys(imm).length===1772&&same(imm,nc.approved_immutable_input_sha256));
  check("1774_actual_native_rows",target.bootstrap_files.length===1774&&Object.keys(np.files).length===1773
    &&nativeTree.truncated===false&&nativeTree.sha===target.packet_tree);
  const actual=Object.fromEntries(nativeTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  check("exact_current_native_path_set",same(Object.keys(actual).sort(),target.bootstrap_files.map(x=>x.path).sort()));
  check("independent_complete_native_tree_reassembly",treeFromFiles(target.bootstrap_files).sha===target.packet_tree);
  for(const row of target.bootstrap_files) {
    check("native_tree_binding:"+row.path,actual[row.path].sha===row.git_blob_sha1&&actual[row.path].size===row.bytes&&actual[row.path].mode===row.mode&&row.mode==="100644");
    check("native_SHA_authority:"+row.path,row.sha256===(row.path==="gate_pins.json"?pins(files["native/gate_pins.json"]).sha256:np.files[row.path]));
  }
  for(const [name,sha] of Object.entries(nc.approved_code_sha256)) check("genuine_current_native_code:"+name,pins(read("native/"+name)).sha256===sha);
  check("actual_native_workflow_reviewed",pins(files["native/WORKFLOW.yml"]).sha256===nc.approved_workflow_sha256);
  const expectedNativeNames=["r64-eight17-qfour-qonetwo-native-evidence.zip","r64-eight17-qfour-qonetwo-native-export-manifest.json","r64-eight17-qfour-qonetwo-bootstrap","r64-eight17-qfour-qonetwo-native"];
  for(const name of expectedNativeNames)check("native_export_path:"+name,files["native/WORKFLOW.yml"].includes(name));
  check("inner_and_export_schema_exact_native",target.inner_member===expectedNativeNames[0]&&target.export_member===expectedNativeNames[1]
    &&target.bootstrap_prefix===expectedNativeNames[2]+"/"&&target.native_prefix===expectedNativeNames[3]+"/"
    &&files["native/WORKFLOW.yml"].includes(target.export_schema));
  check("original_native_stage_order_and_count",files["native/run_gate.py"].includes('need(len(record["targets"]) == 2 and len(record["stages"]) == 6')
    &&code.includes('run["native_processes_started"] == run["native_launch_attempts"] == 6')
    &&code.includes('len(run["stages"]) == 6 and len(run["targets"]) == 2'));
  check("same_object_after_every_stage",code.includes('guard["new_object_hashes"] == original_objects')
    &&code.includes('guard["accepted_import_count"] == guard["actual_link_count"] == 46')
    &&code.includes('guard["restored_objects"] == {"status": "passed", "count": 46}')
    &&code.includes('guard["failures"] == [] and guard["mode_failures"] == []'));
  check("full_runtime_guard_after_every_stage",code.includes('for stage in run["stages"]:\n        runtime_guard(')
    &&code.includes('run["latest_postcheck"] == run["stages"][-1]["postcheck"]'));
  check("all_historical_cohorts_retained",code.includes('== (35, 3, 2, 1, 1, 1, 1, 1, 1)')
    &&code.includes('run["original_compiler_binary_sha256"] is None')
    &&code.includes('run["original_full_std_inventory"] is None'));
  const accepted=json("native/accepted_imports.json"),closure=json("native/EXACT_SOURCE_CLOSURE.json");
  check("exact46_inputs_and48source_nodes",accepted.imports.length===46&&new Set(accepted.imports.map(x=>x.module)).size===46
    &&Object.keys(target.source_graph).length===48&&same(target.source_graph,closure.graph));
  for(const row of accepted.imports)check("accepted_graph_exact:"+row.module,same(target.source_graph[row.module],row.imports));
  check("both_target_sources_remain_frozen",target.targets.length===2&&target.endpoints.length===2&&same(target.targets.map(({authority_source_file,authority_audit_file,...rest})=>rest),np.targets));
  for(let i=0;i<target.targets.length;i++) {
    const t=target.targets[i],ep=target.endpoints[i],src=read(t.authority_source_file),aud=read(t.authority_audit_file),sr=json(target.source_review_files[i].file);
    check("target_body:"+i,pins(src).bytes===t.source_bytes&&pins(src).sha256===t.source_sha256&&pins(aud).bytes===t.audit_bytes&&pins(aud).sha256===t.audit_sha256);
    check("original17_14_five_complete_type:"+i,ep.module===t.module&&ep.endpoint===t.endpoints[0]
      &&ep.original_binders===17&&ep.original_premises===14&&ep.conclusion_implications===5
      &&src.includes(ep.full_declaration+" := by")&&aud.includes(ep.audit_literal_type)
      &&pins(ep.literal_type).sha256===ep.literal_type_sha256&&pins(ep.audit_literal_type).sha256===ep.audit_literal_type_sha256);
    check("genuine_repaired_source_review:"+i,sr.status==="PASS_UNCOMPILED"&&sr.module===t.module&&sr.endpoint===ep.endpoint
      &&sr.source.sha256===t.source_sha256&&sr.audit.sha256===t.audit_sha256
      &&sr.complete_source_type===ep.literal_type&&sr.complete_literal_audit_type===ep.audit_literal_type);
    check("source_review_whole_body_pin:"+i,pins(files[target.source_review_files[i].file]).sha256===target.source_review_files[i].sha256);
    check("only_current_axiom_print_output:"+i,!/^#check /m.test(aud)&&aud.split("\n").filter(x=>/^#/.test(x)).length===1
      &&aud.includes("#print axioms "+ep.endpoint));
    check("target_direct_imports:"+i,same([...src.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),t.source_imports)
      &&same(target.source_graph[t.module],t.source_imports));
  }
  check("exact_QFour8_QOneTwo17_supports",target.endpoints[0].literal_support.length===8&&target.endpoints[1].literal_support.length===17);
  check("no_sorry_or_unrelated_audit_acceptance",code.includes('"sorryAx" not in text')&&code.includes('"error:" not in text')
    &&code.includes('text[:reports[0].start()].strip() == "" and text[reports[0].end():].strip() == ""')
    &&code.includes('len(axioms) == len(set(axioms)) and set(axioms) <= allowed_axioms'));
  const omitted=target.expected_omissions;
  check("exact_one_workflow_omission",omitted.length===1&&target.bootstrap_files.filter(x=>x.path.endsWith(".olean")).length===1
    &&omitted[0].export_path===target.bootstrap_prefix+omitted[0].packet_path&&omitted[0].reason==="not_the_new_object");
  const historical=accepted.imports.find(x=>x.module.endsWith(".OuterElevenTenEightFourNineSeventeen")),omittedRow=target.bootstrap_files.find(x=>x.path===omitted[0].packet_path);
  check("exact_original_omitted_provider",same(omitted[0].original_provider,historical.object)
    &&omittedRow.git_blob_sha1===historical.object.git_blob&&omittedRow.sha256===historical.object.sha256
    &&omittedRow.bytes===historical.object.bytes&&parseInt(omittedRow.mode.slice(-3),8)===historical.object.original_mode);
  check("strict1773_export_plus1774_original_guard",code.includes('len(expected_bootstrap) == 1774 and len(actual_bootstrap) == 1773')
    &&code.includes('set(actual_bootstrap) == set(expected_bootstrap) - omitted_paths')
    &&code.includes('export["omitted_regular_files"] == [{"path": omitted[0]["export_path"], "reason": "not_the_new_object"}]'));
  const omissionRegression=verifyOmittedPinRegression({pins:np,target,workflow:files["native/WORKFLOW.yml"]});
  check("translated_DATA_pin_loop_report_exact",same(omissionRegression,json("PIN_OMISSION_REGRESSION.json")));
  for(const row of omissionRegression.checks)check("translated_pin_loop:"+row.check,row.passed);
  const omissionRepair=json("PIN_OMISSION_REPAIR.json");
  check("current_omission_repair_source_identity",same(omissionRepair.change.whole_after,pins(code))
    &&same(omissionRepair.change.whole_before,pins(read("prior/omitted_pin_rejected_aff6/collect_original.py"))));
  check("current_omission_repair_exact_single_span",code.split(omissionRepair.change.after).length===2
    &&code.replace(omissionRepair.change.after,omissionRepair.change.before)===files["prior/omitted_pin_rejected_aff6/collect_original.py"]);
  const runtime=json("native/runtime_manifest.json"),counts={};
  for(const row of runtime.files)counts[row.type]=(counts[row.type]??0)+1;
  check("all_runtime_records_and_original_unknown_modes",runtime.files.length===5145
    &&same(counts,{file:4672,directory:461,symlink:12})&&runtime.files.filter(r=>r.type==="symlink").every(r=>!("mode" in r)));
  check("exact_runtime_manifest_body",pins(files["native/runtime_manifest.json"]).sha256===target.runtime.inventory.sha256
    &&same(target.runtime,np.runtime)&&target.runtime.actual_runtime_entry_count===5151);
  const byPath=Object.fromEntries(runtime.files.map(x=>[x.path,x]));
  check("exact_runtime_records_SHA",sha256(utf8(canon(byPath)))==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229");
  const trees=json("PARENT_TREES.json");
  for(const name of ["root","research","checkpoints"])check("complete_original_publication_parent_tree:"+name,trees[name].truncated===false&&gitTreeHash(trees[name].tree)===trees[name].sha);
  check("exact_original_parent_tree_path",trees.root.sha===cfg.publication.parent_tree
    &&trees.root.tree.find(x=>x.path==="research").sha===trees.research.sha
    &&trees.research.tree.find(x=>x.path==="checkpoints").sha===trees.checkpoints.sha
    &&trees.checkpoints.tree.find(x=>x.path==="f86-eight17-qfour-qonetwo-retry1-native-20261225").sha===target.packet_tree);
  check("publication_new_checkpoint_only",cfg.publication.parent_commit===cfg.original.head
    &&cfg.publication.output_root==="research/checkpoints/f86-qfour-qonetwo-retry1-original-archive-custody-20261225/actual_51960905267_1"
    &&!trees.checkpoints.tree.some(x=>x.path==="f86-qfour-qonetwo-retry1-original-archive-custody-20261225")
    &&cfg.publication.git_object_writes_only===true&&cfg.publication.ref_updates===0
    &&cfg.publication.full_blob_readbacks===true&&cfg.publication.raw_archive_chunks===true);
  const manifest=json("SOURCE_MANIFEST.json"),excluded=["INPUTS.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json"];
  check("complete_manifest_path_set",same(manifest.files.map(x=>x.path).sort(),Object.keys(files).filter(k=>!excluded.includes(k)).sort()));
  for(const row of manifest.files)check("current_manifest_identity:"+row.path,row.mode==="100644"&&same({bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1},pins(files[row.path])));
  const immutableNames=Object.keys(files).filter(k=>k!=="INPUTS.json"&&k!=="INDEPENDENT_CONTROL_REVIEW.json").sort();
  check("exact_current_immutable_path_set",same(Object.keys(cfg.immutable_files).sort(),immutableNames));
  for(const name of immutableNames)check("current_immutable_body:"+name,pins(files[name]).sha256===cfg.immutable_files[name]);
  check("current_target_binding_digest",cfg.target_bindings.file==="TARGET_BINDINGS.json"&&cfg.target_bindings.sha256===pins(files["TARGET_BINDINGS.json"]).sha256);
  const cd=json("CONFIG_DELTA.json");
  let forward=JSON.parse(files["prior/eight16/INPUTS.json"]);
  for(const group of cd.groups){check("config_exact_before:"+group.key,same(forward[group.key],group.before));forward[group.key]=group.after;}
  forward.immutable_files=Object.fromEntries(immutableNames.map(name=>[name,pins(files[name]).sha256]));
  check("whole_config_forward_exact",JSON.stringify(forward,null,2)+"\n"===files["INPUTS.json"]);
  let inverse=JSON.parse(files["INPUTS.json"]);
  for(const group of [...cd.groups].reverse()){check("config_exact_after:"+group.key,same(inverse[group.key],group.after));inverse[group.key]=group.before;}
  inverse.immutable_files=baseCfg.immutable_files;
  check("whole_config_inverse_exact",JSON.stringify(inverse,null,2)+"\n"===files["prior/eight16/INPUTS.json"]);
  const req=json("CONTROL_REVIEW_REQUIREMENTS.json");
  check("current_independent_review_contract",req.required_status==="PASS_QFOUR_QONETWO_RETRY1_46_ORIGINAL_DATA_COLLECTOR_INACTIVE"
    &&req.schema===1&&req.expected_packet_files===Object.keys(files).length&&req.expected_immutable_files===immutableNames.length
    &&same(req.approved_code_sha256,{"collect_original.py":pins(code).sha256})
    &&req.native_proof_execution_approved===false&&req.current_review_pending===true);
  check("required_literal_scope_and_missing_log",same(req.original_native_scope,target.scope)&&req.original_job_log_requests_by_collector===0
    &&req.proposed_original_artifact_requests===1&&req.original_log_unavailable===true&&req.original_inner_unknown_before_acquisition===true);
  const early=json("EARLY_SCOPE.json");
  check("early_source_and_workflow_preserved",same(early.source,json("PIN_OMISSION_REPAIR.json").change.whole_before)&&same(early.workflow,pins(workflow))&&same(early.target_bindings,pins(files["TARGET_BINDINGS.json"])));
  check("no_read_or_publication_of_private_transfer_file",Object.keys(files).every(k=>!k.split("/").some(p=>p.toUpperCase()==="TRANSFER_PRIVATE.JSON")));
  return {schema:1,status:"PASS_AUTHOR_DATA_CHECKS_ONLY",passed:records.length,failed:[],checks:records,
    reviewed_scope:"Exact disabled original DATA collector source/control contract; no original acquisition or code execution.",
    execution:{Python_AST:0,collector:0,Lean:0,checker:0,controller:0,project_helper:0,model:0,original_provider:0,refs:0},
    current_independent_approval:null,native_acceptance:null,P196_status:"UNDECIDED"};
}
