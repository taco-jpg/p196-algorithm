function makeEvidenceUtilities() {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const rot=(v,n)=>(v>>>n)|(v<<(32-n));
  function sha256(input){
    const n=input.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(input);b[n]=128;
    const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
    const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),w=new Uint32Array(64);
    for(let off=0;off<size;off+=64){
      for(let i=0;i<16;i++)w[i]=dv.getUint32(off+i*4,false);
      for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rot(x,7)^rot(x,18)^(x>>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>>10)))>>>0;}
      let [a,c,d,e,f,g,j,k]=h;
      for(let i=0;i<64;i++){const t1=(k+(rot(f,6)^rot(f,11)^rot(f,25))+((f&g)^(~f&j))+K[i]+w[i])>>>0,t2=((rot(a,2)^rot(a,13)^rot(a,22))+((a&c)^(a&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
      const out=[a,c,d,e,f,g,j,k];for(let i=0;i<8;i++)h[i]=(h[i]+out[i])>>>0;
    }
    return Array.from(h,x=>x.toString(16).padStart(8,"0")).join("");
  }
  function utf8encode(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return Uint8Array.from(a);}
  function utf8decode(b){const parts=[];let buf=[];for(let i=0;i<b.length;){let n=b[i++];if(n>=128){let more,min;if(n>=194&&n<=223){more=1;min=128;n&=31;}else if(n>=224&&n<=239){more=2;min=2048;n&=15;}else if(n>=240&&n<=244){more=3;min=65536;n&=7;}else throw Error("Invalid UTF8 lead");if(i+more>b.length)throw Error("Truncated UTF8");for(let j=0;j<more;j++){const v=b[i++];if((v&192)!==128)throw Error("Invalid UTF8 continuation");n=(n<<6)|(v&63);}if(n<min||n>0x10ffff||(n>=0xd800&&n<=0xdfff))throw Error("Invalid UTF8 scalar");}if(n<=65535)buf.push(n);else{n-=65536;buf.push(0xd800+(n>>>10),0xdc00+(n&1023));}if(buf.length>=4096){parts.push(String.fromCharCode(...buf));buf=[];}}if(buf.length)parts.push(String.fromCharCode(...buf));return parts.join("");}
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
  function b64decode(raw){const s=raw.replace(/\s/g,"");if(s.length%4)throw Error("Invalid base64 length");const out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let p=0;for(let i=0;i<s.length;i+=4){const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)],c=s[i+2]==="="?0:table[s.charCodeAt(i+2)],d=s[i+3]==="="?0:table[s.charCodeAt(i+3)];if(a<0||b<0||c<0||d<0)throw Error("Invalid base64 character");const v=(a<<18)|(b<<12)|(c<<6)|d;if(p<out.length)out[p++]=(v>>>16)&255;if(p<out.length)out[p++]=(v>>>8)&255;if(p<out.length)out[p++]=v&255;}return out;}
  const crcTable=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);crcTable[n]=c>>>0;}
  function crc32(b){let c=0xffffffff;for(let i=0;i<b.length;i++)c=crcTable[(c^b[i])&255]^(c>>>8);return(c^0xffffffff)>>>0;}
  function indexZip(bytes){
    const dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),u16=o=>dv.getUint16(o,true),u32=o=>dv.getUint32(o,true);
    const safe=p=>p&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===".."||x===".")&&!/^[A-Za-z]:/.test(p);
    let end=-1;for(let i=bytes.length-22;i>=Math.max(0,bytes.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===bytes.length){end=i;break;}
    if(end<0||u16(end+4)||u16(end+6)||u16(end+8)!==u16(end+10))throw Error("ZIP end/disk");
    const count=u16(end+10),size=u32(end+12),central=u32(end+16);if(count===65535||size===0xffffffff||central===0xffffffff||central+size!==end)throw Error("ZIP64/directory extent");
    const entries=[],seen=new Set();let at=central,total=0;
    for(let i=0;i<count;i++){
      if(u32(at)!==0x02014b50)throw Error("ZIP central signature");
      const flags=u16(at+8),method=u16(at+10),crc=u32(at+16),compressed=u32(at+20),length=u32(at+24),nl=u16(at+28),el=u16(at+30),cl=u16(at+32),disk=u16(at+34),attrs=u32(at+38),local=u32(at+42);
      const path=utf8decode(bytes.subarray(at+46,at+46+nl)),type=(attrs>>>16)&0o170000;
      if(flags&1||disk||![0,8].includes(method)||!safe(path)||seen.has(path)||![0,0o100000].includes(type)||path.endsWith("/"))throw Error("Unsafe/nonregular ZIP entry "+path);
      if(u32(local)!==0x04034b50||u16(local+6)!==flags||u16(local+8)!==method)throw Error("ZIP local header");
      const lnl=u16(local+26),lel=u16(local+28),data=local+30+lnl+lel;if(utf8decode(bytes.subarray(local+30,local+30+lnl))!==path||data+compressed>central)throw Error("ZIP local path/extent");
      entries.push({path,method,flags,crc32:crc.toString(16).padStart(8,"0"),bytes:length,compressed_bytes:compressed,local_offset:local,data_offset:data});
      seen.add(path);total+=length;at+=46+nl+el+cl;
    }
    if(at!==end)throw Error("ZIP count mismatch");const sorted=entries.slice().sort((a,b)=>a.local_offset-b.local_offset);for(let i=1;i<sorted.length;i++)if(sorted[i].local_offset<sorted[i-1].data_offset+sorted[i-1].compressed_bytes)throw Error("ZIP overlap");
    return{format:"ORIGINAL_GITHUB_ZIP",bytes:bytes.length,count,uncompressed_bytes:total,central_offset:central,entries};
  }
  return{sha256,utf8encode,utf8decode,b64decode,crc32,indexZip};
}

function defsSha1(bytes) {
  const n=bytes.length, padded=new Uint8Array(((n+9+63)>>6)<<6);
  padded.set(bytes);padded[n]=128;
  const bits=n*8;
  for(let i=0;i<8;i++)padded[padded.length-1-i]=Math.floor(bits/2**(8*i))&255;
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n)),w=new Uint32Array(80);
  for(let off=0;off<padded.length;off+=64){
    for(let i=0;i<16;i++)w[i]=(padded[off+4*i]<<24)|(padded[off+4*i+1]<<16)|(padded[off+4*i+2]<<8)|padded[off+4*i+3];
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}
      const v=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=v;}
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function defsGitBlob(bytes, U) {
  const prefix=U.utf8encode("blob "+bytes.length+"\0"),all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return defsSha1(all);
}
const _U = makeEvidenceUtilities();
function H(text){const b=_U.utf8encode(text);return {bytes:b.length,sha256:_U.sha256(b),git_blob:defsGitBlob(b,_U)};}


function checkRuntime(I,H){
const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
let n=0;for(const k of ["controller","reader","workflow","source_review_contract"]){const p=I.pairs[k],d=I.delta[k];C(k+"_pins",pin(p.before,d.before)&&pin(p.after,d.after));let f=p.before;for(const r of d.frames){C(k+"_"+r.id+"_forward",f.split(r.before).length-1===r.count);f=f.split(r.before).join(r.after);n++;}C(k+"_exact_forward",f===p.after);let b=p.after;for(const r of [...d.frames].reverse()){C(k+"_"+r.id+"_inverse",b.split(r.after).length-1===r.count);b=b.split(r.after).join(r.before);}C(k+"_exact_inverse",b===p.before);}
C("nineteen_frames",n===19);
function blocks(s,re){const m=[...s.matchAll(re)],r={};for(let i=0;i<m.length;i++)r[m[i][1]]=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length);return r;}
const o=blocks(I.pairs.controller.before,/^(?:def|class) (\w+)\b/gm),c=blocks(I.pairs.controller.after,/^(?:def|class) (\w+)\b/gm);
C("28_blocks",Object.keys(c).length===28&&eq(Object.keys(c),Object.keys(o)));
for(const r of I.bindings.controller){C("block_"+r.name,pin(o[r.name],r.before)&&pin(c[r.name],r.after));C("classification_"+r.name,(o[r.name]===c[r.name])===r.literal);}
C("five_changed",eq(Object.keys(c).filter(k=>c[k]!==o[k]),I.delta.changed_top_level_blocks));C("23_literal",eq(Object.keys(c).filter(k=>c[k]===o[k]),I.delta.unchanged_top_level_blocks));
for(const[k,rows]of Object.entries(I.delta.controller.inner_replacements)){let s=o[k];for(const r of rows){C("inner_"+k+"_"+r.id,s.split(r.before).length-1===r.count);s=s.split(r.before).join(r.after);}C("inner_complete_"+k,s===c[k]);}
const om=blocks(o.NativeGate,/^    def (\w+)\b/gm),cm=blocks(c.NativeGate,/^    def (\w+)\b/gm);
C("seven_methods",eq(Object.keys(cm),["__init__","sources","objects","require_integrity","direct_dependencies","stage","execute"]));C("literal_stage",cm.stage===om.stage&&pin(cm.stage,I.bindings.native_stage.after));
C("literal_limits",c.native_limits===o.native_limits&&c.child_limits===o.child_limits);
C("literal_dependency_integrity",["sources","objects","require_integrity","direct_dependencies"].every(k=>cm[k]===om[k]));
C("strict_commands",I.pairs.controller.before.match(/^FLAGS=.+$/m)?.[0]==='FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'&&I.pairs.controller.after.match(/^FLAGS=.+$/m)?.[0]===I.pairs.controller.before.match(/^FLAGS=.+$/m)?.[0]&&[...I.pairs.controller.after.matchAll(/^FLAGS=/gm)].length===1);
C("frozen_limits",I.pairs.controller.after.includes("CAP=8*1024**3")&&I.pairs.controller.after.includes("BUDGET=1200")&&I.pairs.workflow.after.includes("timeout --signal=TERM --kill-after=10s 1200")&&I.pairs.workflow.after.includes("ulimit -v 8388608"));
C("read_only_workflow",I.pairs.workflow.after.includes("permissions:\n  contents: read\n  actions: read"));
C("original_parser",H(I.parser).sha256==="5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5");
C("distinct_controls",c.preflight.includes('assert len(reviewers)==len(set(reviewers))==2'));
return a;
}

function checkBindings(I,H){
const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);},r=I.contract.roles;
C("actual_core_parent",I.actual.sha==="af78dcf521d4ac0a1feab9b87c7258a573766139"&&I.actual.parents.length===1&&I.actual.parents[0].sha===I.dataActual.sha);
C("actual_data_parent",I.dataActual.sha==="07c0637b8d7b0667fb4c14a352bbee2387c50f2b"&&I.dataActual.parents[0].sha==="6f2a113c73d0bdba5b7b9b27ff3b3b088253ccb3");
C("52_roles",Object.keys(r).length===52&&Object.keys(I.roleLeaves).length===52);
for(const[k,p]of Object.entries(r)){const e=I.roleLeaves[k];C("role_"+k,e.path===p.path&&e.sha===p.git_blob&&e.size===p.bytes&&e.mode==="100644"&&e.type==="blob");}
const kept=Object.keys(r).filter(k=>I.oldContract.roles[k]?.git_blob===r[k].git_blob);C("38_inherited_roles",kept.length===38&&kept.every(k=>r[k].sha256===I.oldContract.roles[k].sha256&&r[k].bytes===I.oldContract.roles[k].bytes));
C("literal_base114",eq({...r.base114_provider_union,path:undefined},{...I.oldContract.roles.complete_provider_union,path:undefined}));
C("all_paths_current",Object.values(r).every(p=>p.path.startsWith(I.prefix+"/")));
const m=JSON.parse(I.manifestText),o=JSON.parse(I.oldManifestText),key=e=>e.original_commit+":"+e.original_path,by=new Map(m.entries.map(e=>[key(e),e])),oldby=new Map(o.entries.map(e=>[key(e),e]));
C("whole_manifests",pin(I.manifestText,r.origin_cache_manifest)&&pin(I.oldManifestText,m.baseline_manifest));
C("384_addresses_67_origins_39_objects",m.entries.length===384&&by.size===384&&Object.keys(m.original_api_commits).length===67&&m.entries.filter(e=>e.content_kind!=="utf8").length===39);
C("346_literal_previous_addresses",o.entries.length===346&&o.entries.every(e=>eq({...e,cache_path:e.cache_path.replace(o.cache_prefix,m.cache_prefix)},by.get(key(e)))));
C("38_new_addresses",m.entries.filter(e=>!oldby.has(key(e))).length===38);
C("coupled_cache_prefix",m.cache_prefix===I.prefix+"/origin-cache"&&I.cacheBinding.cache_prefix===m.cache_prefix&&I.pairs.reader.after.includes('CACHE_PREFIX = "'+m.cache_prefix+'"'));
const b=I.cacheBinding;C("actual_snapshot",b.snapshot_commit===I.dataActual.sha&&b.snapshot_tree===I.dataActual.tree.sha&&b.snapshot_cache_tree===I.cacheTree&&b.address_count===384&&b.original_api_commit_count===67&&b.opaque_member_count===39);
C("no_original_reacquisition",b.original_endpoint_requests===0&&b.original_log_body_reads===0&&b.opaque_payloads_read_during_preparation===0&&b.historical_git_fetches===0);
C("12_scoped_core_changes",I.coreDelta.length===12&&I.coreDelta.every(d=>d.path.startsWith(I.prefix+"/"))&&I.coreDelta.filter(d=>d.before).length===1&&I.coreDelta.find(d=>d.before).path===I.prefix+"/scope.json");
return a;
}

function checkScope(I){
const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),s=I.scope,p=I.project;
C("inactive_scope",s.status==="PREPARED_INACTIVE"&&s.source_commit===null&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
C("fixed7_11_21_117",s.new_module_count===7&&s.new_endpoint_count===11&&s.old_module_count===117&&s.new_native_stages===21&&s.provider_union_count===117&&s.legacy_module_count===6&&s.legacy_graft_count===111);
C("ready117",s.portable_provider_ready_count===117&&s.origin_cache_snapshot_binding_pending===false&&s.received_native8_three_restoration_binding_pending===false);
C("no_old_work",s.old_builds===0&&s.old_replays===0&&s.new_tool_builds===0&&s.new_trace_files===0&&s.new_ledger_entries===0&&s.receiver_original_requests_in_this_gate===0&&s.canonical_verifier_invoked===false);
C("project124",p.project_order.length===124&&p.old_module_count===117&&p.new_module_count===7&&p.new_endpoint_count===11&&p.new_native_stages===21);
C("eleven_types",I.fullTypes.modules.length===7&&I.fullTypes.new_module_count===7&&I.fullTypes.new_endpoint_count===11);
C("117_original_objects",Object.keys(I.oldObjects).length===117);
for(let n=0;n<s.targets.length;n++){const t=s.targets[n],tm=I.fullTypes.modules[n];C("full_types_"+n,t.module===tm.module&&eq(t.endpoints,tm.endpoints)&&t.endpoints.every(e=>tm.raw_public_types[e].trim()===tm.raw_expanded_types[e].trim()&&tm.full_public_types[e]===tm.raw_public_types[e].trim()&&tm.full_expanded_types[e]===tm.raw_expanded_types[e].trim()));C("direct_import_order_"+n,t.imports.every(m=>m==="Std"||I.oldObjects[m]||s.targets.slice(0,n).some(q=>q.module===m)));}
C("five_freeze_fields",eq(I.contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
C("two_distinct_controls",I.contract.distinct_reviewer_strings_required===true&&eq(I.contract.controls_required,["root","independent"]));
return a;
}

function rootNative7Checks(I,H){return [...checkRuntime(I,H),...checkBindings(I,H),...checkScope(I)];}
export function assembleRootInput(staticInput,references,contents){const I=JSON.parse(JSON.stringify(staticInput));for(const r of references){const t=contents[r.target.join(".")];if(typeof t!=="string")throw Error("Missing whole reference "+r.path);const h=H(t);if(!["bytes","sha256","git_blob"].every(k=>h[k]===r[k]))throw Error("Reference mismatch "+r.path);let p=I;for(const k of r.target.slice(0,-1)){if(!(k in p))p[k]={};p=p[k];}p[r.target[r.target.length-1]]=r.format==="json"?JSON.parse(t):t;}return I;}
export async function reproduceRootControl(staticInput,references,readWholeFile){const contents={};for(const r of references)contents[r.target.join(".")]=await readWholeFile(r);const input=assembleRootInput(staticInput,references,contents);return rootNative7Checks(input,H);}
