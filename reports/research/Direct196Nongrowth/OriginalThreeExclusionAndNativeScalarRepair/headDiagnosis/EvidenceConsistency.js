const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();
function inspect(I){
 const checks=[];const C=(id,ok,d)=>{checks.push({id,pass:!!ok,detail:d});if(!ok)throw Error(id);};
 for(const [k,v] of Object.entries(I.files)){const p=U.pin(v.raw);C(k+":exact-body",p.git_blob===v.pin.git_blob&&p.sha256===v.pin.sha256&&p.bytes===v.pin.bytes,p);}
 const J=k=>JSON.parse(I.files[k].raw),attempts=[];
 for(const ver of ["R0","R1"]){const R=J(ver+"Run"),O=J(ver+"Outcome"),V=J(ver+"Review"),M=J(ver+"Manifest"),S=R.stages[0],post=R.failure_postcheck;
 C(ver+":single-failed-head-stage",R.stages.length===1&&S.module==="P196.Direct196Nongrowth.K3NotNineHeadRefinement"&&S.stage==="compile"&&S.returncode===124&&S.timeout===true,{module:S.module,stage:S.stage,seconds:S.seconds});
 C(ver+":matching-authenticated-outcome",O.first_failure.seconds===S.seconds&&V.first_failure.seconds===S.seconds&&O.first_failure.returncode===124&&V.first_failure.returncode===124,O.run_id);
 C(ver+":no-forward-replay-audit",V.second_module_started===false&&V.official_replay_started===false&&V.imported_audit_started===false,V);
 C(ver+":no-new-target-object",R.targets.length===0&&V.completed_targets===0&&V.new_objects===0&&Object.keys(post.new_object_hashes).length===0,true);
 C(ver+":212-imports-preserved",post.status==="passed"&&post.accepted_import_count===212&&post.actual_link_count===212&&post.failures.length===0,{original:R.original207_import_count,additional:R.additional_import_count});
 C(ver+":runtime-preserved",R.failure_runtime_postcheck.status==="passed"&&R.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",R.runtime.compiler_sha256);
 C(ver+":empty-log",O.first_failure.log_bytes===0&&V.first_failure.log_bytes===0&&S.log_sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",true);
 C(ver+":direct-imports-historical-copies",R.additional_import_snapshot["P196/Direct196Nongrowth/OneNineClockFrontier.olean"]==="80a1de9943bfcfd581f7c55baf587c27e2e0556c03505f9adffad569527c11f3"&&R.additional_import_snapshot["P196/Actual196NongrowthAdjacency/OuterElevenForwardPrefix.olean"]==="8afd60020271cb9578cf12e8eba5e2533bf9d75df8af5fd3d544742b92a135cd",R.additional_original_acceptance);
 C(ver+":prefix-historical-source-object",R.compatibility_binding.selected_source_hashes["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]===I.files.Prefix.pin.sha256&&R.accepted_import_snapshot["P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.olean"]==="d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92",R.compatibility_binding.original_run_id);
 const src=Object.values(M.files).find(x=>x.sha256===(ver==="R0"?I.files.HeadR0.pin.sha256:I.files.R1Source.pin.sha256));
 C(ver+":observed-source-identified",!!src,src);
 C(ver+":head-dependency-graph",JSON.stringify(R.source_graph["P196.Direct196Nongrowth.K3NotNineHeadRefinement"])===JSON.stringify(["P196.Direct196Nongrowth.OneNineClockFrontier"]),R.source_graph["P196.Direct196Nongrowth.K3NotNineHeadRefinement"]);
 C(ver+":forward-awaits-head",JSON.stringify(R.source_graph["P196.Direct196Nongrowth.K3NotNineForwardRefinement"])===JSON.stringify(["P196.Direct196Nongrowth.K3NotNineHeadRefinement","P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix"]),R.source_graph["P196.Direct196Nongrowth.K3NotNineForwardRefinement"]);
 attempts.push({version:ver,run:O.run_id,source:(ver==="R0"?I.files.HeadR0:I.files.R1Source).pin,source_commit:O.source_commit,stage:S.module+".compile",seconds:S.seconds,exit:124,compiler_log_bytes:0,forward_started:false,new_objects:0,outcome:I.files[ver+"Outcome"].pin,independent_failure_review:I.files[ver+"Review"].pin,run_receipt:I.files[ver+"Run"].pin});
 }
 const N=J("NativeHistory"),third=N.observations[2];
 C("third-observation-separately-qualified",third.run===51723128004&&third.original_evidence_commit===null&&N.hotspot_identified===false,third);
 C("current-global-imports-predecessor",I.files.GlobalSelected.raw.includes("import P196.Direct196Nongrowth.K3NotNinePredecessorRefinement"),true);
 C("predecessor-imports-forward",I.files.Predecessor.raw.startsWith("import P196.Direct196Nongrowth.K3NotNineForwardRefinement"),true);
 C("forward-imports-head",I.files.Forward.raw.startsWith("import P196.Direct196Nongrowth.K3NotNineHeadRefinement"),true);
 C("R1-diagnostic-markers-after-scalar",I.files.R1Source.raw.includes("#check scalar_head_cases")&&I.files.R1Source.raw.indexOf("#check scalar_head_cases")>I.files.R1Source.raw.indexOf("private theorem scalar_head_cases"),true);
 C("R1-finite-split-observed",I.files.R1Source.raw.includes("rcases hbCases with")&&I.files.R1Source.raw.includes("rcases hrCases with")&&I.files.R1Source.raw.includes("rcases hsCases with")&&I.files.R1Source.raw.includes("rcases huCases with"),"Only static source structure inspected; no branch evaluated.");
 return {schema:"p196-review387-r64-timeout-evidence-consistency-v1",status:"PASS_BOUNDED_READ_ONLY_EVIDENCE_INSPECTION",checks:checks.length,results:checks,attempts,third_reported_only:third,source_bottleneck_localized:false,proof_classifications_replayed:0,old_native_auditors_reexecuted:0,native:0,host:0,source_mutations:0,activation:0};
}
