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


return function check(input,built){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ok(name,passed,evidence){checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error(name);}
 function pinEq(text,pin){const actual=H.textPin(text);return ["bytes","sha256","git_blob"].every(k=>actual[k]===pin[k]);}
 const source=built.source,audit=built.audit,meta=built.metadata;
 const p=U.signature(input.parent_source,"actual196_older_third_sixth_frontier"),s=U.signature(source,input.endpoint);
 const original=U.signature(input.accepted_original_source,"actual196_older_incoming_forks");
 const parentPeer=JSON.parse(input.parent_review),futurePeer=JSON.parse(input.future_review);
 ok("Exact frozen source",pinEq(source,input.expected.source));
 ok("Exact complete audit",pinEq(audit,input.expected.audit));
 ok("Exact metadata source and audit",pinEq(source,meta.source)&&pinEq(audit,meta.audit));
 ok("One new full24 public endpoint",(source.match(/^theorem /gm)||[]).length===1&&s.names.length===24);
 ok("Original24 caller binders unchanged",s.binderText===p.binderText&&p.binderText===original.binderText);
 ok("No caller D5 premise",!s.binderText.includes("columnSum d L 5"));
 ok("Whole prior714d source conclusion literal",s.returnType===("("+p.returnType+") ∧\n"+input.extra).trim());
 ok("New conclusion exactly supplied guarded consequence",input.extra.trim().startsWith("(r = 6 → columnSum d L 5 = 14 →"));
 ok("Exact third-prefix guard remains",input.extra.includes("wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
 ok("Literal imports only prior714d and future17",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdSixthFrontier","P196.Direct196Nongrowth.ThreeGrowthSixthFourteen"]));
 ok("No proof shortcut",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|Lean\.ofReduceBool/.test(source));
 ok("Bounded Lean options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ok("Both lexical scopes include backCarry namespace",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 ok("Both whole types delimiter-balanced",U.balanced(s.source_type)&&U.balanced(audit.slice(audit.indexOf("example"),audit.lastIndexOf(":="))));
 ok("One complete example and axiom query",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
 const tmp=audit.replace(/^example\b/m,"theorem audit_binding");
 const as=U.signature(tmp.slice(0,tmp.lastIndexOf(":="))+" := by\n  skip\n","audit_binding");
 const oldTmp=input.parent_audit.replace(/^example\b/m,"theorem parent_audit");
 const pa=U.signature(oldTmp.slice(0,oldTmp.lastIndexOf(":="))+" := by\n  skip\n","parent_audit");
 ok("Full audit retains original binders",as.binderText===s.binderText);
 ok("Full expanded parent audit inverse",as.returnType===("("+pa.returnType+") ∧\n"+input.extra).trim());
 ok("Full exact24 audit application",audit.includes(input.module+"."+input.endpoint+" "+s.names.join(" ")));
 ok("Exact full axiom name",audit.endsWith("#print axioms "+input.module+"."+input.endpoint+"\n"));
 ok("Exact endpoint metadata",meta.endpoints.length===1&&meta.endpoints[0].argument_count===24&&meta.endpoints[0].complete_public_header===s.header&&eq(meta.endpoints[0].argument_names,s.names));
 for(const [name,raw,git]of [
  ["accepted Foundation",input.foundation,"8a865176625283648a8a20dd2411ed77670eb0a2"],
  ["accepted original OlderForks",input.accepted_original_source,"d067bee0694afb3281454df90e9d1fd12998c798"],
  ["accepted TwoRank",input.two_rank,"8cf6490d54ae995a1fa09c303dc949511e426189"],
  ["accepted FifthHistory",input.accepted_fifth_history,"e36647005adcc37d0ad92d8355f3e8ce28b6c55f"],
  ["parent actual714d",input.parent_source,"f3b71d5f9ae46d54222de9ac09e7b1a6584fe897"],
  ["parent generic714d",input.parent_generic,"f2af529ee8aa8ac865f7cb1106eb271b60e8ad29"],
  ["Root future17",input.future_source,"6a6f6ec3b56d89e8304ecf4dcf670bb42af2c525"],
  ["future17 audit",input.future_audit,"e6ca7c230d4a05cf09d7a1ce9b8f7686f8833186"]
 ])ok("Exact supplied authority "+name,H.textPin(raw).git_blob===git);
 ok("Parent actual source review211+23 bound",parentPeer.passed===211&&parentPeer.findings_count===23&&pinEq(input.parent_source,parentPeer.actual.source)&&pinEq(input.parent_audit,parentPeer.actual.audit)&&pinEq(input.parent_generic,parentPeer.generic.source));
 ok("Future source review188+14 bound",futurePeer.checks===188&&futurePeer.findings.length===14&&pinEq(input.future_source,futurePeer.source)&&pinEq(input.future_audit,futurePeer.audit));
 for(const name of ["canonical_next_columns","retained_third_sixth_ports"])ok("Exact copied helper "+name,U.decl(source,name)===U.decl(input.parent_source,name));
 const fifth=U.decl(input.accepted_fifth_history,"FifthHistory");
 ok("FifthHistory exact width join",fifth.includes("W = V+1 ∧ L = W+1"));
 ok("FifthHistory exact E prefix",fifth.includes("columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2]"));
 ok("FifthHistory exact A growth",fifth.includes("carry (columnSum a V) V = 1"));
 ok("Retained first conjunction complete14 projections",source.includes("hFifth, _hAP0, hU6, _hfZero, hfG, hVU, _hLU,\n    _hPair, _hB6Old, _hUBOld, _hbZero, _hbTerminal, _hbOuter, hClock4"));
 ok("FifthHistory complete10 projections",source.includes("_hV5, _hW6, hWV, _hLW, _hIncoming,\n    hEPrefix, haG, _heLow5, _heBack4, _hAAlternatives"));
 ok("E growth from exact clock index3",source.includes("have heG : carry (columnSum e W) W = 1 :=\n    congrArg (fun w : List Nat => w[3]!) hClock4"));
 ok("E4 actual r6 normalization",source.includes("change columnSum e W 4 = r-2 at hE4\n  rw [hr6] at hE4\n  change columnSum e W 4 = 4 at hE4"));
 ok("A4 exact retained prefix projection",source.includes("have hA4 := congrArg (fun w : Word => w[4]!) hAP\n  change columnSum a V 4 = 13 at hA4"));
 const future=U.signature(input.future_source,"three_growth_fourteen_forces_six_or_fifteen");
 ok("Future public17 arguments exact",eq(future.names,["f","a","e","N","hf","ha","he","hN","hfG","haG","heG","hFA","hAE","hD5","hF4","hA4","hE4"]));
 ok("Future public result exact",future.returnType==="a 5 = 14 ∧ e 5 = 9 ∧ (f 5 = 6 ∨ f 5 = 15)");
 ok("Future17 called once",U.count(source,"ThreeGrowthSixthFourteen.three_growth_fourteen_forces_six_or_fifteen")===1);
 ok("Future actual argument map",source.includes("(columnSum f U) (columnSum a V) (columnSum e W) U\n      (NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f U hf)\n      hAAdmissible hEAdmissible hU6 hfG hAGrow hEGrow\n      hFA hAE hD5 (Or.inr hF4) hA4 hE4"));
 for(const [shift,next]of [[3,2],[2,1],[1,0]]){
  const right=next===0?"t":"t-"+next;
  ok("Explicit canonical time shift "+shift,source.includes("rw [show t-"+shift+"+1 = "+right+" by omega]"));
 }
 ok("Actual F/A width normalization",source.includes("have hAAdmissible : Admissible (U+1) (columnSum a V)")&&source.includes("simpa only [hVU] using haG"));
 ok("Actual E width normalization",source.includes("have hWU : W = U+2 := by omega")&&source.includes("simpa only [hWU] using heG"));
 ok("Actual current D5 is transported through SAME E edge",source.includes("have hAt := (hEDedge 5 (by omega)).trans hDCurrent\n    simpa only [hWU] using hAt"));
 let oldBody=input.parent_source.slice(p.end,input.parent_source.indexOf("\n#print axioms",p.end));
 oldBody=oldBody.slice(":= by\n".length);let forward=oldBody;
 for(const r of input.proof_recipes){ok("Unique forward recipe "+r.label,U.count(forward,r.before)===1);forward=U.one(forward,r.before,r.after,r.label);}
 ok("Five exact proof adaptation recipes",input.proof_recipes.length===5&&forward===built.proof);
 let reverse=built.proof;
 for(const r of [...input.proof_recipes].reverse()){ok("Unique inverse recipe "+r.label,U.count(reverse,r.after)===1);reverse=U.one(reverse,r.after,r.before,r.label);}
 ok("Complete prior proof bytes recovered",reverse===oldBody);

 ok("Whole retained older witness projected once",U.count(source,"obtain ⟨j, J, hj, hBranch⟩ := hParent.2.2")===1);
 ok("SAME J/K witnesses returned directly",source.includes("refine ⟨hFuture.1, hFuture.2.1, j, g, J, G,\n      hj, hg, hJC, hGJ, hJP, hGP, hjNG, hgNG, ?_⟩"));
 ok("No witness reselection operator",!source.includes("Classical.choose")&&!source.includes("Classical.epsilon"));
 ok("Actual predecessor times retained",input.extra.includes("Canonical (orbit 196 (t-6)) j J")&&input.extra.includes("Canonical (orbit 196 (t-7)) k K"));
 ok("SAME predecessor width joins retained",input.extra.includes("J = C ∧ K = J"));
 ok("Exact J/K prefixes retained",input.extra.includes("wordPrefix (columnSum j J) 5 = [2,7,1,8,4]")&&input.extra.includes("wordPrefix (columnSum k K) 5 = [1,3,10,13,11]"));
 ok("Both actual nongrowing clocks retained",input.extra.includes("carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0"));
 ok("Existing physical third supplier used once",U.count(source,"OlderThirdBranchSixthFrontier.third_prefix_sixth_frontier")===1);
 ok("Actual full profile projected from hData",source.includes("hKBack6 hJBack6 hCBack6 hBBack6 hData.2.1 hFuture.2.2"));
 ok("All four refinement bits from actual admissible rows",["hKBack6 := backCarry_bounded (columnSum g G) C 6 hKAdmissible.2.2.1","hJBack6 := backCarry_bounded (columnSum j J) C 6 hJAdmissible.2.2.1","hCBack6 := backCarry_bounded (columnSum c C) C 6","hBBack6 := backCarry_bounded (columnSum b B) C 6 hBAdmissible.2.2.1"].every(x=>source.includes(x)));
 ok("Only actual width aliases rewritten in final refinement",source.includes("simpa only [hGC, hJC, hBC] using hRefined"));
 ok("K5 fixed12 and J back6 fixed1",input.extra.includes("columnSum k K 5 = 12")&&input.extra.includes("backCarry (columnSum j J) J 6 = 1"));
 ok("All low6 fixed1,0,1,0",["carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0"].every(x=>input.extra.includes(x)));
 const compact=x=>x.replace(/\s+/g,"");
 ok("F6 full actual correlated row",compact(input.extra).includes("columnSumfU5=6∧columnSumjJ5=5∧columnSumcC5=11∧columnSumbB5=2∧backCarry(columnSumkK)K6=0∧backCarry(columnSumcC)C6=0∧backCarry(columnSumbB)B6=1"));
 ok("F15 full actual correlated row",compact(input.extra).includes("columnSumfU5=15∧columnSumjJ5=6∧columnSumcC5=13∧columnSumbB5=7∧backCarry(columnSumkK)K6=1∧backCarry(columnSumcC)C6=1∧backCarry(columnSumbB)B6=0"));
 const rows=[
  {x:12,y:5,z:11,w:2,v:6,bk:0,bj:1,bh:0,bg:1,lk:1,lj:0,lh:1,lg:0},
  {x:12,y:6,z:13,w:7,v:15,bk:1,bj:1,bh:1,bg:0,lk:1,lj:0,lh:1,lg:0}
 ];
 for(let i=0;i<rows.length;i++){const r=rows[i];
  ok("Supplied refined row"+i+" is exact parent middle formula",r.x===12&&r.y===5+r.bk&&r.z===10+2*r.bk+r.bj&&r.w===4*r.bk+2*r.bj+r.bh&&r.v===1+8*r.bk+4*r.bj+2*r.bh+r.bg&&r.lh===1&&r.lg===0);
  ok("Supplied refined row"+i+" satisfies four joined balances",r.y+10*r.lk+10===2*r.x+1+r.bk&&r.z+10*r.lj===2*r.y+r.bj&&r.w+10*r.lh+10===2*r.z+r.bh&&r.v+10*r.lg===2*r.w+1+r.bg);
  ok("Supplied refined row"+i+" has only actual binary cuts",["bk","bj","bh","bg","lk","lj","lh","lg"].every(k=>r[k]===0||r[k]===1));
 }
 ok("Original K11/F9 boundary incompatible only with guarded F6or15",9!==6&&9!==15&&p.returnType.includes("PublicSixthProfile"));
 ok("Original K13 family excludes guarded F6 by bound",6+8<17);
 ok("Original K13 family excludes F15 for either binary H-back6",15<17&&15+8>17+1);
 ok("No fresh table or assignment enumeration in Lean",!/^def /m.test(source)&&U.count(source,"decide")===U.count(input.helpers,"decide")+U.count(built.proof,"decide"));
 ok("New arithmetic is confined to the supplied full profile",input.refiner.includes("OlderThirdBranchSixthFrontier.SixthProfile")&&input.refiner.includes("rcases hCases with hEleven | hTwelve | hThirteen"));
 ok("Both dependencies remain source-reviewed/native-pending",meta.source_dependencies.every(x=>x.status==="INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING"));
 ok("No host/native/provider/ref in scope",input.scope.host===0&&input.scope.native===0&&input.scope.provider_original===0&&input.scope.refs===0&&input.scope.new_scalar_search===false);
 const findings=[
  {id:1,topic:"Public domain",finding:"All24 original caller binders are byte-identical to the accepted OlderForks and frozen714d interfaces."},
  {id:2,topic:"Whole parent",finding:"The complete714d conclusion remains the first conjunct; its complete definition-expanded literal audit is preserved by an exact inverse."},
  {id:3,topic:"Conditional refinement",finding:"Only the new conclusion uses r=6, actual current D5=14 and the exact H-prefix[4,14,2,16,8]. No new public hypothesis is added."},
  {id:4,topic:"Retained witnesses",finding:"The proof obtains J/K from the retained OlderForks branch and returns those same functions, widths, canonical times, prefixes and nongrowing clocks."},
  {id:5,topic:"Width and clock custody",finding:"The actual FifthHistory definition supplies W=V+1, E4=r-2 and A growth; the unchanged retained conjunction supplies V=U+1, F growth and the four-clock vector."},
  {id:6,topic:"Future edges",finding:"F→A, A→E and E→D are reconstructed from the same canonical rows using the copied helper, explicit time equalities and internally derived time/width room."},
  {id:7,topic:"Shared future API",finding:"The exact independently reviewed seventeen-argument theorem is called once at N=U, with F4=17, A4=13, E4=4 and the actual transported D5=14."},
  {id:8,topic:"Future result",finding:"The shared theorem supplies A5=14, E5=9 and F5=6 or15. These are not inferred from a separately chosen future row."},
  {id:9,topic:"Prior third frontier",finding:"The existing full24 physical supplier is called on the same K/J/H/G/F rows and four nongrowing joins, with the retained exact prefixes."},
  {id:10,topic:"Refinement arithmetic",finding:"The private linear argument removes K5=11 and13 only after F5=6 or15 is available. It refines the existing K5=12 formula without a new census."},
  {id:11,topic:"First correlated row",finding:"F5=6 forces (K5,J5,H5,G5)=(12,5,11,2) and sixth back carries(K,J,H,G)=(0,1,0,1)."},
  {id:12,topic:"Second correlated row",finding:"F5=15 forces (K5,J5,H5,G5)=(12,6,13,7) and sixth back carries(K,J,H,G)=(1,1,1,0)."},
  {id:13,topic:"Common actual cuts",finding:"Both rows retain low6(K,J,H,G)=(1,0,1,0), J-back6=1, exact canonical widths and the original correlated predecessor prefixes."},
  {id:14,topic:"Boundary qualification",finding:"Both original nine-valued boundaries remain in the unguarded parent; their exclusion is confined to the added D5=14 consequence."},
  {id:15,topic:"Scope",finding:"This is a uniform actual canonical-row implication. It makes no fixed-width model, global realizability or general branch-exclusion claim."},
  {id:16,topic:"Source provenance",finding:"Two parent private helpers are copied literally, the growing-future API is reused publicly, and every proof adaptation has a complete inverse."},
  {id:17,topic:"Data qualification",finding:"The executable checks inspect exact contracts, supplied authority bytes, two declared rows and algebraic joins. They do not rerun author prefix searches or Lean."},
  {id:18,topic:"Readiness",finding:"This is an author source/data validation. Independent source review and original native verification are separate pending gates."}
 ];
 return{schema:"p196-third-older-future-fourteen-author-checks-v1",status:"PASS_AUTHOR_SOURCE_DATA_NATIVE_PENDING",checks,passed:checks.length,failed:0,findings_count:findings.length,findings,
  module:input.module,source:H.textPin(source),audit:H.textPin(audit),full_endpoint_count:1,public_argument_counts:[24],
  full_endpoint_table:meta.endpoints,parent_source:H.textPin(input.parent_source),future_source:H.textPin(input.future_source),
  exact_refined_rows:rows,proof_recipe_count:input.proof_recipes.length,scope:input.scope};
}
