"use strict";
/* Metadata-only successor review; original whole review remains literal. */
  const H = (function () { function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256}; })();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}


function reviewDelta(I) {
 const rows=[],ck=(id,ok)=>rows.push({id,passed:!!ok});
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const O=JSON.parse(I.original_policy),N=JSON.parse(I.selected_policy),A=JSON.parse(I.original_activation),B=JSON.parse(I.selected_activation);
 const marker='"tools/check_documentation_language.py": {\n      "mode": "100644"',fixed=marker.replace("100644","100755");
 ck("literal-forward",I.original_policy.split(marker).length===2&&I.original_policy.replace(marker,fixed)===I.selected_policy);
 ck("literal-inverse",I.selected_policy.split(fixed).length===2&&I.selected_policy.replace(fixed,marker)===I.original_policy);
 ck("policy-pin",pin(I.selected_policy).git_blob==="e69e10e7a58cb55d5cee06bb5623ec6710809c0e"&&pin(I.selected_policy).bytes===4071);
 ck("activation-pin",pin(I.selected_activation).git_blob==="846e8fc8699badf6bf60b9d17a692c28ed763a89"&&pin(I.selected_activation).bytes===35242);
 const expected=JSON.parse(I.original_policy);expected.unchanged_policy_files["tools/check_documentation_language.py"].mode="100755";ck("only-policy-mode-field",eq(expected,N));
 const path=A.packet+"/POLICY_BASELINE.json",E=JSON.parse(I.original_activation),p=pin(I.selected_policy);
 E.unchanged_policy_files["tools/check_documentation_language.py"].mode="100755";
 E.reviewed_files[path]={mode:"100644",...p};E.delta.find(r=>r.path===path).new.git_blob=p.git_blob;
 ck("exact-manifest-forward",eq(E,B));
 const inverse=JSON.parse(I.selected_activation);inverse.unchanged_policy_files["tools/check_documentation_language.py"].mode="100644";inverse.reviewed_files[path]=A.reviewed_files[path];inverse.delta.find(r=>r.path===path).new=A.delta.find(r=>r.path===path).new;
 ck("exact-manifest-inverse",eq(inverse,A));
 for(const [k,v] of Object.entries(A.reviewed_files))if(k!==path)ck("unchanged:"+k,eq(v,B.reviewed_files[k]));
 ck("base-confirms-mode",I.base_tree_row.mode==="100755"&&I.base_tree_row.sha===N.unchanged_policy_files["tools/check_documentation_language.py"].git_blob);
 ck("original853-1-preserved",I.original_result.passed===853&&I.original_result.failed===1&&I.original_result.rows.filter(r=>!r.passed)[0].id==="policy-original-tree.tools/check_documentation_language.py");
 ck("resolved-finding",B.unchanged_policy_files["tools/check_documentation_language.py"].mode===I.base_tree_row.mode);
 ck("same-targets-and-code",I.code_names.every(k=>eq(A.reviewed_files[A.packet+"/"+k],B.reviewed_files[B.packet+"/"+k])));
 ck("uninvoked-successor",B.mode==="maintenance_only"&&B.independent_control_review===null);
 ck("same-activation-guards",eq(A.parents,B.parents)&&A.event_before===B.event_before&&A.base_commit===B.base_commit&&B.delta.length===57&&Object.keys(B.reviewed_generated_outputs).length===0);
 const native={...B,mode:"native",independent_control_review:{status:"PASS",map:"0123456789abcdef0123456789abcdef01234567"},activation_scope:"Required maintenance first; native only after unchanged PASS_NATIVE_READY."};
 ck("conditional-transition-only-three-fields",eq(Object.keys(B).filter(k=>!eq(B[k],native[k])).sort(),["activation_scope","independent_control_review","mode"]));
 ck("no-execution",I.scope.native_actions===0&&I.scope.python_executions===0&&I.scope.ref_mutations===0);
 return {schema:"p196.terminal.ci.distinct-controller-peer.delta.v1",status:rows.every(r=>r.passed)?"PASS_METADATA_REPAIR":"FINDING",passed:rows.filter(r=>r.passed).length,failed:rows.filter(r=>!r.passed).length,rows,resolves:"POLICY-MODE-1",scope:I.scope};
}


function reviewSelected(I) {
 const r=reviewDelta(I),rows=r.rows,ck=(id,ok)=>rows.push({id,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=JSON.parse(I.selected_packet),O=JSON.parse(I.original_packet),T=I.selected_trees,U=I.original_trees;
 ck("selected-packet-physical",gitBlob(I.selected_packet)==="ed4f40016c9c412a1d3c72e1bf59f8a29d8c24a4"&&H.utf8(I.selected_packet).length===21763);
 ck("selected-56-inputs",P.files.length===56);
 for(const old of O.files){const now=P.files.find(x=>x.path===old.path);ck("packet-file:"+old.path,old.path==="POLICY_BASELINE.json"?now.git_blob===gitBlob(I.selected_policy):eq(old,now));}
 const tuples=t=>Object.fromEntries(t.tree.map(x=>[x.path,[x.mode,x.type,x.sha]]));
 for(const [a,b,next] of [["root","candidate","research"],["root/research","candidate/research","checkpoints"],["root/research/checkpoints","candidate/research/checkpoints","direct196-5c8c"],["root/research/checkpoints/direct196-5c8c","candidate/research/checkpoints/direct196-5c8c","terminal-three-ci"]]){
  const x=tuples(T[a]),y=tuples(U[b]);ck("selected-tree-siblings:"+a,eq([...new Set([...Object.keys(x),...Object.keys(y)])].filter(k=>!eq(x[k],y[k])).sort(),[next]));
 }
 const leaves=T["root/research/checkpoints/direct196-5c8c/terminal-three-ci"].tree.filter(x=>x.type==="blob");
 ck("selected-complete56-leaves",leaves.length===56&&!T["root/research/checkpoints/direct196-5c8c/terminal-three-ci"].truncated);
 for(const f of P.files){const x=leaves.find(y=>y.path===f.path);ck("selected-leaf:"+f.path,!!x&&x.sha===f.git_blob&&x.size===f.bytes&&x.mode==="100644");}
 ck("corrected-root-tree",T.root.sha==="6072bee7f5e5081eb5b49fe52dee1d7e340e2870");
 ck("author-only13-delta",JSON.parse(I.author_delta).checks.passed===13&&JSON.parse(I.author_delta).checks.failed===0);
 r.passed=rows.filter(x=>x.passed).length;r.failed=rows.filter(x=>!x.passed).length;r.status=r.failed?"FINDING":"PASS_SELECTED_METADATA_AND_TREE";return r;
}
if(typeof module!=="undefined")module.exports={reviewDelta,reviewSelected};
