function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


function verifyMirrorForwardCompletion(input){
 const checks=[];const ok=(name,p)=>{if(!p)throw Error(name);checks.push({check:name,status:"PASS"});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,q)=>s.split(q).length-1;
 const rec=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 const F=input.files,A=JSON.parse(F["PublicAPI.json"]),T=JSON.parse(F["FullPublicTypes.json"]),C=JSON.parse(F["SourceClosure.json"]),J=input.inverse;
 const g=F["ZeroGapMirrorNineForwardDeparture.lean.txt"],a=F["ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean.txt"];
 ok("Authorship disclosure",A.authoring.draft_author==="/root/zero_gap_review"&&A.authoring.completion_author==="/root/current_gaps"&&A.authoring.four_draft_source_bodies_changed===false);
 const draft=JSON.parse(input.draft_index_raw);ok("Exact historical draft",gitBlob(input.draft_index_raw)==="9acf12da16852255bb79b1211f2adc99055ae90b");
 for(const f of draft.files){const b=F[f.name];ok("Frozen draft "+f.name,typeof b==="string"&&gitBlob(b)===f.git_blob&&utf8(b).length===f.bytes&&sha256Text(b)===f.sha256);}
 for(const[name,body]of Object.entries(F)){const r=rec(body),p=input.identities[name];ok("Complete file identity "+name,r.bytes===p.bytes&&r.computed_git_blob===p.git_blob&&r.computed_git_blob===p.computed_git_blob&&r.sha256===p.sha256);}
 ok("Exact selected PublicAPI identity",gitBlob(F["PublicAPI.json"])==="a19c8e64736b7fb078e1cbd86370cad1c01e41b9");
 ok("Exact selected full-type identity",gitBlob(F["FullPublicTypes.json"])==="ed675988e948d2b54d2ccb8453e087a4680a8707");
 ok("Exact full creation/derivation inverse",gitBlob(input.inverse_raw)==="6a188ca428e746a340b0f78e400cc65e775fd51a"&&same(JSON.parse(input.inverse_raw),J));
 ok("Eight whole creations retained",J.creations.length===8&&J.creation_count===8&&J.frozen_lean_and_audits_unchanged===true);
 for(const c of J.creations)ok("Whole empty→file creation "+c.filename,c.before===""&&c.after===F[c.filename]&&same(rec(c.after),c.after_identity));
 let stages=0;for(const d of J.derivations){let text=d.before;for(const s of d.stages){if(text.slice(s.offset,s.offset+s.from.length)!==s.from)throw Error("Forward span mismatch");const next=text.slice(0,s.offset)+s.to+text.slice(s.offset+s.from.length);if(next.slice(s.offset,s.offset+s.to.length)!==s.to)throw Error("Inverse span mismatch");text=next;stages++;}
 ok("Whole forward derivation "+d.name,text===d.after);
 for(const s of [...d.stages].reverse())text=text.slice(0,s.offset)+s.from+text.slice(s.offset+s.to.length);
 ok("Whole inverse derivation "+d.name,text===d.before);}
 ok("Six exact derivation stages",stages===6&&J.stage_count===6&&J.correspondence_count===2);
 for(const c of J.exact_correspondences)ok("Literal donor correspondence "+c.name,c.before===c.after);
 const helper=input.helper_copy,canonical=input.canonical_copy;
 ok("Original generic copy donor identity",gitBlob(input.donors.generic_old)==="00b8a5a9717558a1328628f48ded922fe4ca86e8");
 ok("Corrected generic copy donor identity",gitBlob(input.donors.generic_corrected)==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769");
 ok("Actual canonical copy donor identity",gitBlob(input.donors.actual)==="bd61465447976ca08b85d59c4fddc560e0a98f8f");
 ok("Private helper whole literal preserved",helper.before===helper.after&&count(g,helper.after)===1&&count(input.donors.generic_old,helper.before)===1&&count(input.donors.generic_corrected,helper.before)===1);
 ok("Canonical prefix block whole literal preserved",canonical.before===canonical.after&&count(a,canonical.after)===1&&count(input.donors.actual,canonical.before)===1);
 ok("Both exact donors remain copy-only",C.copy_only_donors.length===2&&C.copy_only_donors.every(x=>x.runtime_dependency===false&&!C.ordered.includes(x.module)));
 function split(header){let at=header.indexOf("\n");const args=[];while(at<header.length){while(/\s/.test(header[at]??""))at++;if(header[at]!== "(")break;const begin=++at;let dep=1;while(dep&&at<header.length){if(header[at]==="(")dep++;if(header[at]===")")dep--;at++;}if(dep)throw Error("Unclosed binder");const b=header.slice(begin,at-1);const colon=b.indexOf(":");if(colon<0)throw Error("No binder type");args.push(...b.slice(0,colon).trim().split(/\s+/));}while(/\s/.test(header[at]??""))at++;if(header[at]!==":")throw Error("No result");return{args,result:header.slice(at+1).trim()};}
 ok("Two exact public endpoints",A.endpoints.length===2&&T.endpoints.length===2&&A.total_explicit_arguments===37);
 for(let k=0;k<2;k++){const e=A.endpoints[k],t=T.endpoints[k],src=k===0?g:a,audit=F[k===0?"ImportedGenericAudit.lean.txt":"ImportedActualAudit.lean.txt"],sp=split(e.full_header);
 ok("Complete source header "+e.role,count(src,e.full_header+e.header_delimiter)===1&&e.header_delimiter===" := by");
 ok("Arity and ordered callers "+e.role,sp.args.length===[24,13][k]&&e.arity===[24,13][k]&&same(sp.args,e.explicit_arguments));
 ok("Full result text "+e.role,sp.result===e.full_result&&t.full_result===e.full_result);
 ok("Full public type and API "+e.role,t.full_header===e.full_header&&t.full_example_header===e.full_example_header&&t.endpoint===e.endpoint&&t.source_git_blob===e.source.git_blob&&same(t.argument_order,e.explicit_arguments));
 ok("Whole full imported example "+e.role,e.full_example_header===e.full_header.replace(/^theorem\s+\w+/,"example")&&count(audit,e.full_example_header+e.header_delimiter)===1&&gitBlob(audit)===e.audit.git_blob);
 ok("Endpoint qualification and source "+e.role,e.endpoint===e.module+"."+e.theorem_name&&e.path==="lean/"+e.module.replaceAll(".","/")+".lean"&&gitBlob(src)===e.source.git_blob);
 }
 ok("Eight complete support definitions",Object.keys(A.full_support_definitions).length===8&&same(A.full_support_definitions,T.full_support_definitions));
 for(const[name,def]of Object.entries(A.full_support_definitions))ok("Exact definition "+name,def.startsWith("def "+name)&&Object.values(input.sources).some(s=>count(s,def)===1));
 const imported=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),seen=new Set();
 for(const row of C.rows){const s=input.sources[row.module],r=rec(s);ok("Exact source row "+row.module,r.bytes===row.bytes&&r.computed_git_blob===row.computed_git_blob&&r.sha256===row.sha256&&same(imported(s),row.imports)&&row.imports.filter(n=>n!=="Std").every(n=>seen.has(n)));seen.add(row.module);}
 ok("Full21-node closure with no omitted source",seen.size===21&&Object.keys(input.sources).length===21&&C.module_count===21&&same([...seen],C.ordered)&&C.missing.length===0);
 ok("No runtime source35 dependency",!C.ordered.some(n=>n.endsWith("ZeroGapSource35FirstDepartureRestriction")||n.endsWith("ZeroGapActualSource35FirstDepartureRestriction")));
 const tuple=s=>{const p=s.lastIndexOf("  exact ⟨");return s.slice(p+9,s.indexOf("⟩",p)).split(",").map(x=>x.trim());};
 const oldTerms=tuple(input.parent_source),newTerms=tuple(a),obtained=a.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim());
 ok("Literal78→79 tuple identity",oldTerms.length===78&&newTerms.length===79&&same(oldTerms,newTerms.slice(0,-1))&&same(oldTerms,obtained)&&newTerms.at(-1)==="hForwardMirror");
 ok("Correct parent source identity",gitBlob(input.parent_source)==="4b366d86b4ca1320c788607e02ed26341ce9b906");
 ok("Same supplied forward row premise remains explicit",A.endpoints[1].explicit_arguments.slice(-4).join(",")==="r,hr,hr2,hrHigh3"&&A.endpoints[1].full_header.includes("Canonical (orbit 196 (k+1)) r W")&&A.endpoints[1].full_header.includes("columnSum r W 2 = 15")&&A.endpoints[1].full_header.includes("carry (columnSum r W) (W-3) = 1"));
 ok("Runtime, census and acquisition remain absent",A.native===null&&A.runtime_admission===null&&A.scalar_census===0&&A.provider_acquisitions===0&&C.native===null&&C.runtime_admission===null);
 return {schema:"p196-mirror-forward-authorship-disclosed-completion-checks-v1",status:"PASS_PROVENANCE_AND_METADATA_ONLY",checks_passed:checks.length,checks,scope:{source_author:"/root/zero_gap_review",completion_author:"/root/current_gaps",independent_authorship_free_source_peer:false,new_source_changes:0,public_arities:[24,13],source_closure:21,creations:8,derivation_stages:6,exact_copy_correspondences:2},native:null,qualification:"The verifier checks exact provenance, completion metadata, full APIs, copied blocks, all inverses and dependency closure. Its reviewer authored the two frozen sources; no independent mathematical peer or Lean execution is claimed."};
}