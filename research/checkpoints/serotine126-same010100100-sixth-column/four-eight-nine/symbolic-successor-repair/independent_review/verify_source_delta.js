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

function gitBlobSha1(bytes) {
  const prefix = new Uint8Array(Array.from("blob " + bytes.length + "\0", c => c.charCodeAt(0)));
  const len = prefix.length + bytes.length, size = Math.ceil((len + 9) / 64) * 64;
  const data = new Uint8Array(size); data.set(prefix); data.set(bytes, prefix.length); data[len] = 128;
  const view = new DataView(data.buffer); view.setUint32(size - 8, Math.floor(len / 0x20000000), false); view.setUint32(size - 4, (len * 8) >>> 0, false);
  const rol = (x, n) => (x << n) | (x >>> (32 - n));
  let h0 = 0x67452301, h1 = 0xefcdab89, h2 = 0x98badcfe, h3 = 0x10325476, h4 = 0xc3d2e1f0;
  const w = new Uint32Array(80);
  for (let off = 0; off < size; off += 64) {
    for (let i = 0; i < 16; i++) w[i] = view.getUint32(off + i * 4, false);
    for (let i = 16; i < 80; i++) w[i] = rol(w[i-3] ^ w[i-8] ^ w[i-14] ^ w[i-16], 1);
    let a = h0, b = h1, c = h2, d = h3, e = h4;
    for (let i = 0; i < 80; i++) {
      let f, k;
      if (i < 20) { f = (b & c) | (~b & d); k = 0x5a827999; }
      else if (i < 40) { f = b ^ c ^ d; k = 0x6ed9eba1; }
      else if (i < 60) { f = (b & c) | (b & d) | (c & d); k = 0x8f1bbcdc; }
      else { f = b ^ c ^ d; k = 0xca62c1d6; }
      const t = (rol(a, 5) + f + e + k + w[i]) >>> 0; e = d; d = c; c = rol(b, 30); b = a; a = t;
    }
    h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0; h4 = (h4 + e) >>> 0;
  }
  return [h0,h1,h2,h3,h4].map(x => x.toString(16).padStart(8,"0")).join("");
}

function reviewFourEightSymbolicSuccessor(input, U, gitBlob) {
 const checks=[], C=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const pin=(name,file,spec)=>{const b=U.utf8encode(file.content);C(name+" complete byte count",b.length===spec.bytes);C(name+" SHA256",U.sha256(b)===spec.sha256);C(name+" Git identity",file.sha===spec.git_blob_sha1&&gitBlob(b)===spec.git_blob_sha1);};
 const d=input.delta,a=input.api,s=input.source.content,o=input.baseline.content,au=input.audit.content,prior=input.prior;
 pin("new source",input.source,d.new_source);pin("baseline source",input.baseline,d.baseline_source);pin("actual failed source copy",input.actualFailed,d.actual_failed_source_copy);pin("unchanged audit",input.audit,d.unchanged_audit);pin("prior genuine review",input.priorRaw,a.prior_independent_source_review);
 C("complete original source/copy equality",o===input.actualFailed.content);
 C("complete original audit equality",au===input.baselineAudit.content&&input.audit.sha===input.baselineAudit.sha);
 C("paired actual source origin",d.new_source.commit==="e72cce08697773072fa054798ed5c130f5a609f2"&&d.unchanged_audit.commit===d.new_source.commit&&a.source_snapshot_commit===d.new_source.commit);
 C("exact four patches",d.patch_count===4&&d.patches.length===4);
 let f=o;
 for(let i=0;i<d.patches.length;i++){const p=d.patches[i];C("patch "+i+" unique original occurrence",f.split(p.before).length===2);C("patch "+i+" exact sequential position",f.indexOf(p.before)===p.offset);f=f.slice(0,p.offset)+p.after+f.slice(p.offset+p.before.length);}
 C("whole forward source",f===s);
 let r=s;
 for(let i=d.patches.length-1;i>=0;i--){const p=d.patches[i];C("patch "+i+" unique inverse occurrence",r.split(p.after).length===2);C("patch "+i+" exact inverse position",r.indexOf(p.after)===p.offset);r=r.slice(0,p.offset)+p.before+r.slice(p.offset+p.after.length);}
 C("whole inverse source",r===o);
 C("actual size difference",U.utf8encode(s).length-U.utf8encode(o).length===-14);
 const endpoint="nine_step_four_eight_nine_fifth_exclusion",fq=a.module+"."+endpoint;
 const start=s.indexOf("theorem "+endpoint)+("theorem "+endpoint).length,end=s.indexOf(" := by",start),type=s.slice(start,end);
 const oldStart=o.indexOf("theorem "+endpoint)+("theorem "+endpoint).length,oldEnd=o.indexOf(" := by",oldStart),oldType=o.slice(oldStart,oldEnd);
 const exStart=au.indexOf("example")+7,exEnd=au.indexOf(" :=",exStart),auditType=au.slice(exStart,exEnd);
 C("complete original public type",type===oldType);
 C("exact expanded imported example",type===auditType);
 C("full type 750 bytes",U.utf8encode(type).length===750);
 C("full type hash",U.sha256(U.utf8encode(type))==="60e3d3f672dc3be62a8a1c0b6d002fdfcbec6be003f902933cdae2f3cf6bb228");
 C("author exact type binding",type===a.full_public_type);
 C("prior genuine full type",type===prior.full_public_type&&prior.full_expanded_type.equal_to_imported_example===true);
 C("one public endpoint",JSON.stringify([...s.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]))===JSON.stringify([endpoint]));
 C("one imported example",[...au.matchAll(/^example\b/gm)].length===1);
 const application=au.slice(au.indexOf(fq,exEnd),au.indexOf("\n\n#print",exEnd)).trim();
 C("complete exact audit application",application===fq+"\n    s L ha hL hclock hheads hthird hterminal hs3 hq3");
 C("actual ten audit arguments",a.explicit_audit_arguments.join(" ")==="s L ha hL hclock hheads hthird hterminal hs3 hq3");
 C("source axiom query",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([fq]));
 C("audit axiom query",JSON.stringify([...au.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([fq]));
 const inv=(text,re)=>[...text.matchAll(re)].map(x=>x[0]);
 C("four imports unchanged",JSON.stringify(inv(s,/^import .+$/gm))===JSON.stringify(inv(o,/^import .+$/gm))&&inv(s,/^import .+$/gm).length===4);
 C("exact imports match original API",JSON.stringify(inv(s,/^import .+$/gm).map(x=>x.slice(7)))===JSON.stringify(a.existing_four_source_imports));
 C("all options unchanged",JSON.stringify(inv(s,/^set_option .+$/gm))===JSON.stringify(inv(o,/^set_option .+$/gm)));
 C("fixed original heartbeat and depth",s.includes("set_option maxHeartbeats 4000000\n")&&s.includes("set_option maxRecDepth 100000\n"));
 C("no new proof bypass",!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(s));
 const helpers=[...s.matchAll(/^private theorem (\S+)/gm)].map(x=>x[1]);
 C("all seven private helpers",JSON.stringify(helpers)===JSON.stringify(["ng_formulas","g_formula","sixth_row_equations","high_chain","growth_1199","nongrowth_2199","nongrowth_2200"]));
 C("entire private helper block unchanged",s.slice(0,s.indexOf("/-- Three forbidden"))===o.slice(0,o.indexOf("/-- Three forbidden")));
 const equality="  have hnext (k : Nat) : R (k + 1) = nextColumns (R k) (W k) := rfl\n";
 C("one exact symbolic successor",s.split(equality).length===2&&!o.includes("have hnext"));
 C("same local row and width aliases",s.includes("  let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2\n  let W : Nat → Nat := fun k => (iterPairs s L k).1\n"+equality));
 C("accepted Foundation definition exact",input.foundation.content===a.foundation.definition_lines_2393_2398&&input.foundation.sha===a.foundation.git_blob_sha1);
 C("exact three transport applications",JSON.stringify(inv(s,/^\s*rw \[← hnext [67]\] at hrow[78]$/gm).map(x=>x.trim()))===JSON.stringify(["rw [← hnext 6] at hrow7","rw [← hnext 7] at hrow8","rw [← hnext 7] at hrow8"]));
 const helperCalls=["growth_1199 (R 6) (W 6) (B 6) (hr 6) (hw 6)\n      hp60 hp61 hp62 hd6 rfl (hb 6) hg6","nongrowth_2199 (R 7) (W 7) (hr 7) (hw 7)\n          hp70 hp71' hp72' hp73' hb7one hg7","nongrowth_2200 (R 7) (W 7) (hr 7) (hw 7)\n          hp70 hp71' hp72' hp73' hb7zero hg7"];
 C("all three original helper applications",helperCalls.every(t=>s.includes(t)));
 C("growth inferred before rewrite",s.includes("have hrow7 := "+helperCalls[0]+"\n    rw [← hnext 6] at hrow7\n    obtain ⟨hp70, hp71, hp72, hp73⟩ := hrow7"));
 C("both nongrowth results inferred before rewrite",helperCalls.slice(1).every(t=>s.includes("have hrow8 := "+t+"\n        rw [← hnext 7] at hrow8\n        obtain ⟨hp80, hp81, hp82, hp83⟩ := hrow8")));
 const suffix="    have hnone :=\n";
 C("entire accepted arithmetic application and final conclusion unchanged",s.slice(s.indexOf(suffix))===o.slice(o.indexOf(suffix)));
 C("original nine actual carry clocks",type.includes("([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0"));
 C("same row6 fourth and fifth",type.includes("(hq3 : (iterPairs s L 6).2 3 = 9)")&&type.endsWith("(iterPairs s L 6).2 4 ≠ 13"));
 C("original terminal bound unchanged",type.includes("(hterminal : ∀ i, i < (iterPairs s L 9).1 →\n      (iterPairs s L 9).2 i ≤ 9)"));
 C("native status unmeasured",input.diagnosis.measured_repair_success===null&&input.diagnosis.native_calls===0&&!input.diagnosis.increased_limits&&input.diagnosis.candidate_internal_cause_proven===false);
 C("actual original failure identity metadata",input.diagnosis.original_run_id===51793475377&&input.diagnosis.original_job_id===160119998907&&input.diagnosis.original_head===d.actual_failed_source_copy.commit);
 const q=input.diagnosis.original_stage_receipt;
 C("original first compile failure metadata",q.status==="FAILED"&&q.kind==="compile"&&q.name==="01-compile"&&q.returncode===1&&!q.timed_out&&!q.warning_seen&&!q.interrupted);
 C("failed source before/after metadata",q.source_hashes_before[a.module]===d.baseline_source.sha256&&q.source_hashes_after[a.module]===d.baseline_source.sha256);
 C("both original target objects null",Object.keys(q.object_hashes_after).length===2&&Object.values(q.object_hashes_before).every(x=>x===null)&&Object.values(q.object_hashes_after).every(x=>x===null));
 C("original reported resource bounds",q.address_space_limit_bytes===8589934592&&q.cpu_affinity.length===1&&q.aggregate_wall_seconds<1200);
 C("diagnosed source site is the old growth call",o.split("\n")[558].trim().startsWith("growth_1199"));
 C("Small45 remains unattempted",input.diagnosis.reported_Small45==="UNATTEMPTED");
 C("old source review remains pending",prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit===d.baseline_source.commit&&prior.checks_failed===0);
 return {checks,full_public_type:type,full_audit_type:auditType,audit_application:application,private_helpers:helpers,public_endpoint:fq};
}

function reviewFourEightPacketMetadata(files, directory, sourceDirectory, delta, U, gitBlob) {
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 for(const name of ["SOURCE_DELTA.json","API_BINDINGS.json","DIAGNOSIS.json","ARGUMENT.md","AUTHOR_CHECKS.json","PUBLICATION_READBACK.json"]) {
  const file=files[name],entry=directory.find(x=>x.name===name),bytes=U.utf8encode(file.content);
  C(name+" actual byte count",bytes.length===entry.size);
  C(name+" actual Git blob",file.sha===entry.sha&&gitBlob(bytes)===entry.sha);
 }
 for(const [name,pin] of [["source",delta.new_source],["audit",delta.unchanged_audit]]) {
  const entry=sourceDirectory.find(x=>x.path===pin.path);
  C("final packet retains paired "+name,!!entry&&entry.sha===pin.git_blob_sha1&&entry.size===pin.bytes);
 }
 return checks;
}
