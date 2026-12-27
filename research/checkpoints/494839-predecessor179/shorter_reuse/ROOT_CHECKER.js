function utf8(s){const a=[];for(let i=0;i<s.length;i++){let c=s.codePointAt(i);if(c>65535)i++;if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function sha256(bytes){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const n=Math.ceil((bytes.length+9)/64)*64,b=new Uint8Array(n);b.set(bytes);b[bytes.length]=128;let bits=BigInt(bytes.length)*8n;for(let j=0;j<8;j++){b[n-1-j]=Number(bits&255n);bits>>=8n;}const r=(x,n)=>(x>>>n)|(x<<(32-n)),w=new Uint32Array(64);for(let off=0;off<n;off+=64){for(let i=0;i<16;i++)w[i]=(b[off+i*4]<<24)|(b[off+i*4+1]<<16)|(b[off+i*4+2]<<8)|b[off+i*4+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&j))+k[i]+w[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;l=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}const q=[a,c,d,e,f,g,j,l];h=h.map((v,i)=>(v+q[i])>>>0);}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}
function review(input) {
  const records=[], checks=[];
  function c(name,pass,details){checks.push({name,pass:!!pass,details});if(!pass)throw Error(name);}
  const own=input.api.own,called=input.api.called,source=input.source;
  const expected=["monotone_forced_one","monotone_forced_two","monotone_guarded_three","unforced_one_with_gate","unforced_two_with_gate","append_forced_one","append_forced_two"];
  c("exact_own_declarations",JSON.stringify(own.map(x=>x.name))===JSON.stringify(expected),own.map(x=>x.name));
  c("exact_called_declaration_count",called.length===50,called.length);
  const prints=[...source.matchAll(/^#print axioms (\w+)$/gm)].map(x=>x[1]);
  c("exact_prints",JSON.stringify(prints)===JSON.stringify(expected),prints);
  c("no_unchecked_proof_escape",!(/\b(?:sorry|admit|native_decide)\b|^\s*(?:unsafe |partial )?axiom\b/m).test(source),null);
  c("exact_imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal22Selected16ShorterProvidersGuards","P196.W20ScalarT240.ActualGuardedTripleReuse"]),null);
  const checked=new Set();
  for (const r of [...own,...called]) {
    const s=input.sources[r.source.git_blob];
    c("source_present:"+r.qualified_name,typeof s==="string",r.source);
    if(!checked.has(r.source.git_blob)){
      c("source_pin:"+r.source.git_blob,utf8(s).length===r.source.bytes&&sha256(utf8(s))===r.source.sha256,r.source);
      checked.add(r.source.git_blob);
    }
    const b=utf8(s).slice(r.start_byte,r.end_byte);
    c("exact_full_span:"+r.qualified_name,b.length===utf8(r.full).length&&sha256(b)===sha256(utf8(r.full)),{start:r.start_byte,end:r.end_byte});
    c("full_decomposition:"+r.qualified_name,r.full===r.type+r.separator+r.body,null);
    for(const part of ["full","type","body"]){
      const p=r[part+"_pin"];
      c(part+"_byte_sha256:"+r.qualified_name,utf8(r[part]).length===p.bytes&&sha256(utf8(r[part]))===p.sha256,{bytes:p.bytes,sha256:p.sha256});
    }
    records.push({qualified_name:r.qualified_name,source:r.source,start_byte:r.start_byte,end_byte:r.end_byte,type:r.type,body_sha256:r.body_pin.sha256,pass:true});
  }
  c("all_new_proofs_fixed_inlet",own.every(r=>r.body.includes("intro eta")),null);
  c("no_finite_arithmetic_evaluation",!source.includes("decide +kernel")&&!source.includes("native_decide"),null);
  return {schema:"p196-shorter-reuse-root-independent-comparison-v1",pass:true,checks,records,source_count:checked.size,own_declarations:own.length,called_declarations:called.length,qualification:"Static source, complete API and mathematical proof review only. Segment SHA256 and full source Git identity are checked; segment Git IDs are not asserted to be materialized objects. No Lean, old arithmetic or model invocation."};
}
