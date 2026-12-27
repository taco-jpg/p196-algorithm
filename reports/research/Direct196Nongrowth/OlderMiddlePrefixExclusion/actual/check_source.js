const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);


return function check(input,built) {
  const checks=[];
  function ok(name,value,evidence){checks.push({name,passed:!!value,...(evidence===undefined?{}:{evidence})});if(!value)throw Error(name);}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function sig(s,n){return U.signature(s,n);}
  function strip(s){s=s.trim();while(s[0]==="("){let d=0,e=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(!d){e=i;break;}}}if(e===s.length-1)s=s.slice(1,-1).trim();else break;}return s;}
  function conj(s){s=strip(s);let p=0,b=0;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;if(s[i]===")")p--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="∧"&&!p&&!b)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("outer conjunction absent");}
  function literal(source,name){let at=source.indexOf("def "+name);if(at<0)throw Error("missing data "+name);at=source.indexOf(":=",at);at=source.indexOf("[",at);let pos=at;function ws(){while(/\s/.test(source[pos]||"")&&pos<source.length)pos++;}function read(){ws();const c=source[pos];if(c==="["||c==="("){const close=c==="["?"]":")";pos++;ws();const out=[];while(source[pos]!==close){out.push(read());ws();if(source[pos]===","){pos++;ws();}else if(source[pos]!==close)throw Error("literal separator");}pos++;return out;}let m=/^\d+/.exec(source.slice(pos));if(!m)throw Error("nonliteral datum");pos+=m[0].length;return Number(m[0]);}return read();}
  const parent=sig(input.parent_source,"actual196_older_incoming_forks");
  const current=sig(built.source,"actual196_older_six_thirteen_excluded");
  const auditTmp=built.audit.replace(/example/,"theorem audit_binding");
  const aud=sig(auditTmp.slice(0,auditTmp.lastIndexOf(" :="))+" := by\n  skip\n","audit_binding");
  const oldTmp=input.parent_audit.replace(/^example/,"theorem audit_binding");
  const oldAud=sig(oldTmp.slice(0,oldTmp.lastIndexOf(" :="))+" := by\n  skip\n","audit_binding");
  const backward=sig(input.backward_source,"two_nongrowing_after_growth_sixth_eighteen");
  const forward=sig(input.forward_source,"nongrowing_six_to_thirteen_forces_next_upper_nine");
  ok("Current source full raw identity",eq(H.textPin(built.source),input.expected.source));
  ok("Current audit full raw identity",eq(H.textPin(built.audit),input.expected.audit));
  ok("Accepted parent source identity",H.textPin(input.parent_source).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798");
  ok("Exact accepted parent source SHA",H.textPin(input.parent_source).sha256==="f5a447f7b7cd7a8628e6599fef8043191b1441802826ad6fba9fb15e20786c46");
  ok("Accepted parent actual path bound",input.parent_exact_binding.path.endsWith("/ActualElevenOlderIncomingForks.lean"));
  ok("Parent source and audit both full24",parent.names.length===24&&oldAud.names.length===24);
  ok("Current full24 preserves all original binder bytes",current.binderText===parent.binderText);
  ok("Current audit full24 preserves original audit binders",aud.binderText===oldAud.binderText);
  ok("All original argument names remain in order",eq(current.names,parent.names));
  ok("Audit argument names match all source names",eq(aud.names,current.names));
  const ret=conj(current.returnType),aret=conj(aud.returnType);
  ok("Whole original conclusion is an exact first component",strip(ret[0])===strip(parent.returnType));
  ok("Whole expanded old audit is an exact first component",strip(aret[0])===strip(oldAud.returnType));
  ok("New consequence is the precise conclusion-side guard",strip(ret[1])===strip(input.scope.new_consequence));
  ok("New audit consequence is byte-identical",strip(aret[1])===strip(ret[1]));
  ok("No new public premise",input.scope.new_public_hypotheses===0&&current.names.length===parent.names.length);
  ok("One public theorem only",(built.source.match(/^theorem /gm)||[]).length===1);
  ok("One literal audit example only",(built.audit.match(/^example/gm)||[]).length===1);
  ok("One full endpoint axiom query only",(built.audit.match(/^#print axioms /gm)||[]).length===1);
  ok("Whole imported type includes every retained old source predicate",["FifthHistory","retainedPairs","retainedTriples","retainedQuadruples","growthSources","forkSources"].every(x=>ret[0].includes(x)));
  ok("Exact backward full19 source",H.textPin(input.backward_source).git_blob==="aad299f44891cd1d43a17f5b86b105f9aa3f2312");
  ok("Exact backward full1 audit",H.textPin(input.backward_audit).git_blob==="ec071cf8f53167a96ff441360b94c6be3bebfeb2");
  ok("Backward full19 binder order",eq(backward.names,["m","k","j","N","hm","hk","hj","hN","hmG","hkNG","hjNG","hmk","hkj","hm4","hk4","hj4","hck4","hcj4","hH4"]));
  ok("Backward exact sixth output",backward.returnType==="nextColumns j (N+1) 5 = 18");
  ok("Forward exact source",H.textPin(input.forward_source).git_blob==="cef1a9a9cf6960ee54e21b123230095cb0172397");
  ok("Forward full8 binder order",eq(forward.names,["h","W","hh","hW","hNG","hThird","hFourth","hNext"]));
  ok("Forward carries and upper9 retained",forward.returnType.replace(/\s/g,"")==="h5≤9∧carryh(W-5)=0∧carryh4=1");
  ok("Source invokes accepted parent once",(input.proof.match(/ActualElevenOlderIncomingForks\.actual196_older_incoming_forks/g)||[]).length===1);
  ok("Source invokes backward supplier once",(input.proof.match(/OlderBranchSixthEighteen\.two_nongrowing_after_growth_sixth_eighteen/g)||[]).length===1);
  ok("Source invokes forward supplier once",(input.proof.match(/NongrowingSixThirteenPrefix\.nongrowing_six_to_thirteen_forces_next_upper_nine/g)||[]).length===1);
  ok("All actual predecessor edges are derived internally",(input.proof.match(/:= canonical_next_columns /g)||[]).length===4);
  ok("Numeric clock bound uses current canonical row",input.proof.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&input.proof.includes("(orbit 196 t) d z L N hd hz"));
  ok("Time19 is derived rather than a public premise",input.proof.includes("have ht19 : 19 ≤ t := by omega")&&!current.binderText.includes("19 ≤ t"));
  let holder=parent.returnType;for(const p of [1,1,2,1])holder=conj(holder)[p-1];
  ok("Actual parent holder projection supplies C6 and C nongrowth",strip(holder).startsWith("6 ≤ C ∧ 6 ≤ B")&&holder.includes("carry (columnSum c C) C = 0"));
  ok("The supplied older witnesses are preserved",input.proof.includes("obtain ⟨j, J, hj, hBranch⟩ := hParent.2.2")&&!input.proof.includes("canonical_exists"));
  for(const [old,now] of [[8,7],[7,6],[6,5],[5,4]])ok("Explicit same-orbit index normalization "+old+" to "+now,input.proof.includes("show t-"+old+"+1 = t-"+now+" by omega"));
  for(const v of ["hKAdmissible","hJAdmissible","hKTerminal","hJTerminal","hMK","hKJ","hCurrent4"])ok("Actual backward argument constructed: "+v,input.proof.includes("have "+v+" :"));
  ok("Width aliases normalized explicitly before supplier",input.proof.includes("simpa only [← hGH]")&&input.proof.includes("simpa only [← hJH]"));
  ok("No carry bit is an extra public assumption",!current.binderText.includes("carry"));
  ok("Contradiction uses the same C-row column5",input.proof.includes("have hEighteen : columnSum c C 5 = 18")&&input.proof.includes("simpa only [hEighteen] using hForward.1"));
  ok("No native or unsound declaration command",!/^\s*(?:axiom|unsafe|opaque)\s/m.test(built.source)&&!/(?:\bsorry\b|\badmit\b|native_decide|run_tac)/.test(built.source));

  const triples=literal(input.accepted_two_rank.content,"retainedTriples");
  const quads=literal(input.accepted_two_rank.content,"retainedQuadruples");
  const forks=literal(input.accepted_fork_supplier.content,"forkSources");
  ok("Accepted TwoRank source bound",H.textPin(input.accepted_two_rank.content).git_blob===input.accepted_two_rank.git_blob);
  ok("All nine retained triples kept",triples.length===9&&built.source.includes("ActualElevenTwoRankRefinedClock00111.retainedTriples"));
  ok("All eleven retained quadruples kept",quads.length===11&&built.source.includes("ActualElevenTwoRankRefinedClock00111.retainedQuadruples"));
  ok("Exact existing fork table has16 rows",forks.length===16);
  forks.forEach((w,i)=>ok("Existing fork row fourth coefficient "+i,w[4]===6||w[4]===15,w[4]));
  function carries(a){const c=[0];for(const x of a)c.push(Math.floor((x+c[c.length-1])/10));return c;}
  const ck=carries([1,3,10,13,11]),cj=carries([2,7,1,8,3]);
  ok("K low carry4 is1 from retained exact prefix",ck[4]===1,ck);
  ok("J low carry4 is0 from retained exact prefix",cj[4]===0,cj);
  const bad=[4,14,2,16,6];
  const removed=triples.filter(x=>eq(x[2],bad)&&x[1][4]===13);
  const allowed=quads.filter(x=>eq(x[3],bad)&&x[2][4]===14);
  ok("Guarded consequence removes exactly two retained triple entries",removed.length===2,removed);
  ok("The G4=14 r7/r8 entries remain permitted",eq(allowed.map(x=>x[0][4]-7),[7,8]),allowed);
  ok("No bare prefix exclusion is asserted",strip(ret[1]).startsWith("columnSum b B 4 = 13 →"));
  ok("Current r range remains exactly5 through8",current.binderText.includes("(hr0 : 5 ≤ r) (hr1 : r ≤ 8)"));
  ok("Only existing accepted prefix rows are inspected",input.scope.preserved_G4_14!==false&&input.scope.preserves_G4_14===true);
  ok("Canonical edge uses the existing accepted representation pattern",input.accepted_growth_supplier.content.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))")&&input.helpers.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
  for(const name of ["representation_next","canonical_admissible","numeric196_width_bounds"])ok("Foundation public API present: "+name,input.foundation.includes("theorem "+name+" "));
  const imports=[...built.source.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
  ok("Exactly the three required literal imports",eq(imports,built.metadata.literal_imports));
  ok("Exact existing parent authority is accepted without object reread",input.authorities[0].status==="ACCEPTED_EXISTING_SOURCE_OBJECT_UNCHANGED");
  ok("Both new generic suppliers remain source-only",input.authorities.slice(1).every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
  ok("No finite18 trace or fixed-width assumption imported",!imports.some(x=>/Finite|Fixed/.test(x))&&!current.binderText.includes("width")&&!input.proof.includes("fixedHistories"));
  ok("Parent first component is supplied by the same call",input.proof.includes("refine ⟨hParent, ?_⟩"));
  const findings=[
   {topic:"Scope",text:"The entire accepted full24 parent and all original canonical rows/current prefix/r bounds are retained. The new fact is conclusion-side G4=13 implies H-prefix is not[4,14,2,16,6]."},
   {topic:"Preserved rows",text:"The genuine retained G4=14 cases with r=7 or r=8 remain. The earlier unguarded branch-exclusion proposal was corrected before this source freeze."},
   {topic:"Canonical edge direction",text:"Four edges at t-8 to t-7 to t-6 to t-5 to t-4 are constructed by representation_next and canonical_columns_agree; their SAME rows come from the accepted parent."},
   {topic:"Time",text:"Parent13≤L and canonical numeric196 width bound2L≤t+7 yield19≤t, sufficient for each explicitly normalized subtraction/successor index."},
   {topic:"Widths",text:"The older nongrowing branch gives G=J=C=H+1. The generic backward call uses N=H and explicit width-only rewrites."},
   {topic:"Low carries",text:"The exact retained K prefix[1,3,10,13,11] gives carry4=1; J prefix[2,7,1,8,3] gives carry4=0."},
   {topic:"Older coefficient",text:"The existing16 forkSources entries all give M4=6 or15. No new predecessor enumeration is performed."},
   {topic:"Backward supplier",text:"The exact19-argument Root source is called once with actual admissibility, clock, edge and prefix projections."},
   {topic:"Forward supplier",text:"The exact8-argument Direct source is called once on the SAME C-row, using the conclusion-side G4=13 guard."},
   {topic:"Contradiction",text:"Both deductions refer to columnSum c C5: the backward chain gives18 and the forward point gives≤9."},
   {topic:"Full24 correction",text:"Accepted source d067/f5a and the full retained audit both have24 explicit arguments. The stale full16 status remains historical metadata."},
   {topic:"Audit",text:"The complete original expanded imported audit is retained literally as the first conjunct of the new full1 example."},
   {topic:"Source readiness",text:"These are author source/data checks and complete literal constructions. They do not establish Lean elaboration, kernel replay, or original admission."},
   {topic:"Execution",text:"No host, native, provider-original, candidate, commit or ref operation is performed."}
  ];
  return {schema:"p196-actual-older-six-thirteen-author-source-data-v1",status:"AUTHOR_SOURCE_DATA_PASS",module:built.metadata.module,source:H.textPin(built.source),audit:H.textPin(built.audit),metadata:H.textPin(built.metadata_raw),checks_count:checks.length,checks_passed:checks.filter(x=>x.passed).length,failed:0,checks,findings_count:findings.length,findings,full_endpoint_count:1,argument_counts:[24],new_public_hypotheses:0,old_parent_exact:true,scope_consequence:ret[1],retained_scope_data:{triples_count:triples.length,quadruples_count:quads.length,excluded_by_guard:removed,preserved_G4_14:allowed},dependencies:input.authorities,host:0,native:0,provider_original:0,refs:0};
};
