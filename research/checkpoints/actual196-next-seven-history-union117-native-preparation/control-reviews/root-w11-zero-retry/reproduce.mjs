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


function retryControlChecks(I,T,H){
 const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const d=JSON.parse(T.delta),f=JSON.parse(T.after["FUNCTION_BINDINGS.json"]),c=JSON.parse(T.after["CONTROL_REVIEW_CONTRACT.json"]),oldc=JSON.parse(T.before["CONTROL_REVIEW_CONTRACT.json"]);
 const pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 C("actual_core_parent",I.core.sha==="f443a3094737188294c7449b53adf6074c728985"&&I.core.parents.length===1&&I.core.parents[0].sha===I.data.sha);
 C("actual_data_parent",I.data.sha==="0b5adbc67199f04068ed20915e3e3114e0efaa13"&&I.data.parents.length===1&&I.data.parents[0].sha==="39b7a3d060b5c1b805073ad66e35bf68e8c8fe76");
 C("exact_data_delta",I.dataDelta.length===3&&I.dataDelta.filter(x=>!x.before).length===2&&I.dataDelta.every(x=>x.path.startsWith(I.prefix+"/")));
 C("exact_core_delta",I.coreDelta.length===15&&I.coreDelta.every(x=>x.before&&x.path.startsWith(I.prefix+"/")));
 function patch(body,p,reverse){let at=body;for(const k of p.path.slice(0,-1))at=at[k];const k=p.path.at(-1),from=reverse?p.after:p.before,to=reverse?p.before:p.after,has=Object.prototype.hasOwnProperty.call(at,k);if(has!==from.present||(has&&!eq(at[k],from.value)))throw Error("Patch mismatch "+p.id);if(to.present)at[k]=to.value;else if(Array.isArray(at))at.splice(Number(k),1);else delete at[k];}
 let jsonCount=0,textCount=0;
 for(const x of d.files){const before=T.before[x.path],after=T.after[x.path];C("whole_pins_"+x.path,pin(before,x.before)&&pin(after,x.after));const actual=[...I.dataDelta,...I.coreDelta].find(e=>e.path===I.prefix+"/"+x.path);const actualBefore=x.path==="scope.json"?H(T.approvedScope):x.before;C("actual_changed_file_"+x.path,actual&&actual.before.sha===actualBefore.git_blob&&actual.after.sha===x.after.git_blob&&actual.before.size===actualBefore.bytes&&actual.after.size===x.after.bytes);let fw=before,iv=after;
 if(x.kind==="json"){let fj=JSON.parse(before),ij=JSON.parse(after);for(const p of x.patches){patch(fj,p,false);jsonCount++;}for(const p of [...x.patches].reverse())patch(ij,p,true);fw=JSON.stringify(fj,null,2)+"\n";iv=JSON.stringify(ij,null,2)+"\n";}
 else {for(const p of x.frames){if(fw.split(p.before).length-1!==p.count)throw Error("Forward text count "+p.id);fw=fw.split(p.before).join(p.after);textCount++;}for(const p of [...x.frames].reverse()){if(iv.split(p.after).length-1!==p.count)throw Error("Inverse text count "+p.id);iv=iv.split(p.after).join(p.before);}}
 C("whole_reversible_"+x.path,fw===after&&iv===before);}
 C("15_files_122_json_6_text_frames",d.files.length===15&&jsonCount===122&&textCount===6);
 function blocks(s,re){const m=[...s.matchAll(re)],o={};for(let j=0;j<m.length;j++)o[m[j][1]]=s.slice(m[j].index,j+1<m.length?m[j+1].index:s.length);return o;}
 const before=T.before["prepare_next_history_gate.py"],after=T.after["prepare_next_history_gate.py"],ob=blocks(before,/^(?:def|class) (\w+)\b/gm),nb=blocks(after,/^(?:def|class) (\w+)\b/gm);
 C("28_original_callable_names",Object.keys(nb).length===28&&eq(Object.keys(nb),Object.keys(ob))&&f.controller.length===28);
 for(const r of f.controller)C("literal_callable_"+r.name,ob[r.name]===nb[r.name]&&r.literal===true&&pin(nb[r.name],r.after)&&pin(ob[r.name],r.before));
 const om=blocks(ob.NativeGate,/^    def (\w+)\b/gm),nm=blocks(nb.NativeGate,/^    def (\w+)\b/gm);
 C("all_seven_native_methods_literal",Object.keys(nm).length===7&&eq(Object.keys(om),Object.keys(nm))&&Object.keys(nm).every(k=>nm[k]===om[k]));
 C("exact_stage5290",nm.stage===om.stage&&pin(nm.stage,f.native_stage.after)&&H(nm.stage).bytes===5290);
 const frames=d.files.find(x=>x.path==="prepare_next_history_gate.py").frames,oldPins=JSON.parse(frames[1].before.slice("INPUT_PINS=".length)),newPins=JSON.parse(frames[1].after.slice("INPUT_PINS=".length));
 const changed=Object.keys(newPins).filter(k=>!eq(newPins[k],oldPins[k]));
 C("49_pins_four_changes",Object.keys(newPins).length===49&&eq(Object.keys(newPins),Object.keys(oldPins))&&eq(changed,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 C("four_changed_pins_actual",changed.every(k=>pin(T.after[k],newPins[k])));
 C("strict_global_flags",after.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&after.includes("1200")&&after.includes("8*1024**3"));
 const roles=Object.entries(c.roles);C("52_role_paths",roles.length===52&&eq(Object.keys(c.roles),Object.keys(oldc.roles))&&roles.every(([k,r])=>r.path===oldc.roles[k].path));
 for(const[k,r]of roles){const e=I.roleLeaves[k];C("actual_role_"+k,e.path===r.path&&e.leaf.sha===r.git_blob&&e.leaf.size===r.bytes&&e.leaf.mode==="100644"&&e.leaf.type==="blob");}
 C("only_five_role_pins_changed",eq(roles.filter(([k,r])=>!eq(r,oldc.roles[k])).map(([k])=>k),["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist"]));
 const m=JSON.parse(T.after["GIT_ORIGIN_CACHE_MANIFEST.json"]),oldm=JSON.parse(T.before["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 C("388_71_39_cache",m.entries.length===388&&Object.keys(m.original_api_commits).length===71&&m.entries.filter(e=>e.content_kind!=="utf8").length===39);
 C("all386_old_mappings_literal",oldm.entries.length===386&&eq(m.entries.slice(0,386),oldm.entries));
 C("all69_origin_records_literal",Object.keys(oldm.original_api_commits).length===69&&Object.entries(oldm.original_api_commits).every(([k,v])=>eq(v,m.original_api_commits[k])));
 C("two_exact_ordinary_additions",d.ordinary_cache_leaf_additions.length===2&&m.entries.slice(386).every(e=>e.content_kind==="utf8"&&d.ordinary_cache_leaf_additions.some(x=>x.path===e.cache_path&&x.sha===e.expected.git_blob_sha1&&x.sha===e.original_leaf.sha)));
 const cb=JSON.parse(T.after["ORIGIN_CACHE_BINDING.json"]);C("actual_cache_snapshot",cb.snapshot_commit===I.data.sha&&cb.snapshot_tree===I.data.tree.sha&&cb.snapshot_cache_tree===I.cacheLeaf.sha&&cb.cache_prefix===I.prefix+"/origin-cache"&&pin(T.after["GIT_ORIGIN_CACHE_MANIFEST.json"],cb.manifest_origin));
 C("no_original_or_opaque_action",cb.original_endpoint_requests===0&&cb.opaque_payloads_read_during_preparation===0&&cb.original_log_body_reads===0&&cb.historical_git_fetches===0&&d.opaque_cache_payload_changes===0);
 const s=JSON.parse(T.after["scope.json"]),os=JSON.parse(T.before["scope.json"]),rt=JSON.parse(T.after["RUNTIME_TARGETS.json"]),schemas=JSON.parse(T.after["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),bindings=JSON.parse(T.after["SOURCE_REVIEW_BINDINGS.json"]);
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const canonical=x=>JSON.stringify(sorted(x)).replace(/[\u007f-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 C("current_target_digest",H(canonical(s.targets)).sha256===c.target_descriptor_sha256&&after.includes('TARGET_DESCRIPTOR_SHA="'+c.target_descriptor_sha256+'"')&&eq(rt.targets,s.targets));
 C("other_six_descriptors_literal",eq(s.targets.slice(1),os.targets.slice(1)));
 C("fixed7_11_21_117",s.targets.length===7&&s.new_module_count===7&&s.new_endpoint_count===11&&s.new_native_stages===21&&s.old_module_count===117&&s.provider_union_count===117&&s.portable_provider_ready_count===117);
 C("prepared_five_fields_unarmed",s.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 C("five_allowed_freeze_fields",eq(c.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 const w=s.targets[0],rev=JSON.parse(T.after["source-reviews/Actual196WidthElevenProfile/COMBINED_REVIEW.json"]),body=T.after["sources/Actual196WidthElevenProfile.lean.txt"];
 C("current_genuine_exact",pin(body,{bytes:w.source_bytes,sha256:w.source_sha256,git_blob:w.source_git_blob})&&pin(T.after["source-reviews/Actual196WidthElevenProfile/COMBINED_REVIEW.json"],w.original_source_review)&&w.original_source_review.commit==="e04ee3424b72f24eb06189d4264d36447545422c");
 C("source_and_original_audit_authority",w.source_origin_commit===rev.reviewed_commit&&w.source_origin_commit===rev.source_origin_commit&&w.source_origin_commit==="cdab7505376c38aaf40eb62ee4570618c7e956de"&&w.audit_origin_commit===rev.audit_origin_commit&&w.audit_origin_commit==="0deb5686023c895e8702182f240da76c662602a9"&&w.audit_git_blob===rev.audit.git_blob&&w.audit_origin_path===rev.audit.path);
 C("snapshot_contract_unchanged",eq(w.review_snapshot_files,{})&&w.review_snapshot_commit===w.source_origin_commit&&schemas.reviewed_snapshot_commit_per_module[w.module]===w.source_origin_commit&&bindings.targets[0].review_snapshot_commit===w.source_origin_commit);
 C("full_W11_types_literal",eq(rev.raw_public_types,I.fullTypes.modules[0].raw_public_types)&&eq(rev.raw_expanded_types,I.fullTypes.modules[0].raw_expanded_types)&&rev.explicit_imported_types===2&&eq(w.argument_order,rev.argument_order)&&eq(w.explicit_argument_counts,rev.explicit_argument_counts));
 C("all_fixed_full_types_preserved",c.roles.project_closure.git_blob===oldc.roles.project_closure.git_blob&&newPins["FULL_TYPE_INVENTORY.json"].git_blob===oldPins["FULL_TYPE_INVENTORY.json"].git_blob&&I.fullTypes.new_endpoint_count===11);
 C("both_distinct_current_reviews_required",eq(c.controls_required,["root","independent"])&&c.distinct_reviewer_strings_required===true&&eq(c.required_literals,oldc.required_literals));
 C("no_old_build_or_replay",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>s[k]===0));
 const approvedScope=JSON.parse(T.approvedScope),normalized=JSON.parse(T.approvedScope),normalizedFields=[];
 for(const k of Object.keys({...approvedScope,...os}))if(!eq(approvedScope[k],os[k]))normalizedFields.push(k);
 for(const k of c.freeze_fields)normalized[k]=os[k];
 C("actual_parent_scope_authenticated",I.approved.sha==="39b7a3d060b5c1b805073ad66e35bf68e8c8fe76"&&pin(T.approvedScope,{bytes:I.approvedScopeLeaf.size,git_blob:I.approvedScopeLeaf.sha,sha256:H(T.approvedScope).sha256}));
 C("exact_five_field_parent_unfreeze",eq([...normalizedFields].sort(),[...c.freeze_fields].sort())&&eq(normalized,os));
 C("current_genuine_28_no_native",rev.checks_passed===28&&rev.checks_failed===0&&rev.native_acceptance===false&&rev.explicit_argument_counts[w.endpoints[0]]===3&&rev.explicit_argument_counts[w.endpoints[1]]===5);
 return a;
}


function retryBindingChecks(I,T,H){
 const a=[],C=(name,pass)=>a.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const core=JSON.parse(T.after["CONTROL_REVIEW_CONTRACT.json"]),bound=JSON.parse(T.boundContract),ready=JSON.parse(T.boundReadiness),beforeReady=JSON.parse(T.after["READINESS.json"]);
 C("actual_bound_doc_parent",I.boundActual.parents.length===1&&I.boundActual.parents[0].sha===I.core.sha);
 C("bound_contract_only_identity",bound.reviewed_commit===I.core.sha&&bound.source_identity_binding_pending===false&&eq({...bound,reviewed_commit:null,source_identity_binding_pending:true},core));
 C("bound_readiness_only_identity",ready.source_core===I.core.sha&&ready.current_source_identity_bound===true&&eq({...ready,source_core:null,current_source_identity_bound:false},beforeReady));
 const modified=I.boundDelta.filter(x=>x.before).map(x=>x.path.slice(I.prefix.length+1));
 C("thirteen_doc_changes_three_modified",I.boundDelta.length===13&&eq(modified,["AUTHOR_CHECKS.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json"]));
 C("ten_docs_only_added",I.boundDelta.filter(x=>!x.before).length===10&&I.boundDelta.filter(x=>!x.before).every(x=>x.path.startsWith(I.prefix+"/retry2_assembly/")));
 const author=JSON.parse(T.authorChecks);C("author_checks_separate_not_replayed",author.passed===507&&author.failed===0&&author.native_processes===0&&author.original_requests===0&&author.ref_mutations===0);
 const n=JSON.parse(T.parentNormalization),p=JSON.parse(T.approvedScope),prepared=JSON.parse(T.before["scope.json"]);
 const pin=(s,q)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===q[k]);};
 C("normalization_record_pins_current",n.source_core===I.core.sha&&n.actual_parent.commit===I.approved.sha&&pin(T.approvedScope,n.actual_parent)&&pin(T.before["scope.json"],n.prepared_scope)&&pin(T.after["scope.json"],n.current_scope)&&pin(T.delta,n.following_metadata_delta));
 C("normalization_exact_five_recorded_patches",n.patches.length===5&&eq(n.allowed_fields,core.freeze_fields)&&n.patches.every(x=>x.path.length===1&&core.freeze_fields.includes(x.path[0])&&x.before.present&&x.after.present&&eq(x.before.value,p[x.path[0]])&&eq(x.after.value,prepared[x.path[0]])));
 let fw=JSON.parse(T.approvedScope),iv=JSON.parse(T.before["scope.json"]);for(const x of n.patches)fw[x.path[0]]=x.after.value;for(const x of [...n.patches].reverse())iv[x.path[0]]=x.before.value;
 C("normalization_whole_record_inverse",JSON.stringify(fw,null,2)+"\n"===T.before["scope.json"]&&JSON.stringify(iv,null,2)+"\n"===T.approvedScope);
 return a;
}
function allRetryControlChecks(I,T,H){return [...retryControlChecks(I,T,H),...retryBindingChecks(I,T,H)];}

export function assembleRetryReview(staticInput,references,contents){
 const X={I:JSON.parse(JSON.stringify(staticInput)),T:{before:{},after:{}}};
 for(const r of references){const s=contents[r.target.join(".")];if(typeof s!=="string")throw Error("Missing whole reference "+r.path);const h=H(s);if(!["bytes","sha256","git_blob"].every(k=>h[k]===r[k]))throw Error("Reference mismatch "+r.path);let at=X;for(const k of r.target.slice(0,-1)){if(!(k in at))at[k]={};at=at[k];}at[r.target.at(-1)]=r.format==="json"?JSON.parse(s):s;}
 return X;
}
export async function reproduceRetryReview(staticInput,references,readWholeFile){
 const contents={};for(const r of references)contents[r.target.join(".")]=await readWholeFile(r);
 const {I,T}=assembleRetryReview(staticInput,references,contents);
 return allRetryControlChecks(I,T,H);
}
