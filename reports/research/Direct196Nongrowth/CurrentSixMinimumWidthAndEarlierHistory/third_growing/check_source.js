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
 function pins(raw,p){const v=H.textPin(raw);return ["bytes","sha256","git_blob"].every(k=>v[k]===p[k]);}
 function auditSig(raw){const t=raw.replace(/^example\b/m,"theorem audit_binding");return U.signature(t.slice(0,t.lastIndexOf(":="))+" := by\n  skip\n","audit_binding");}
 const g=U.signature(built.generic_source,input.generic.endpoint),a=U.signature(built.actual_source,input.actual.endpoint),p=U.signature(input.parent_source,"actual196_older_third_sixth_fourteen");
 const ga=auditSig(built.generic_audit),aa=auditSig(built.actual_audit),pa=auditSig(input.parent_audit);
 for(const part of ["generic","actual"]){
  const source=built[part+"_source"],audit=built[part+"_audit"],m=built[part+"_metadata"],s=part==="generic"?g:a,as=part==="generic"?ga:aa;
  ok(part+" exact source",pins(source,input.expected[part+"_source"]));
  ok(part+" exact complete audit",pins(audit,input.expected[part+"_audit"]));
  ok(part+" complete metadata pins",pins(source,m.source)&&pins(audit,m.audit));
  ok(part+" one public endpoint",(source.match(/^theorem /gm)||[]).length===1&&m.endpoints.length===1);
  ok(part+" exact full arity",s.names.length===(part==="generic"?7:24)&&m.endpoints[0].argument_count===s.names.length);
  ok(part+" complete metadata header",m.endpoints[0].complete_public_header===s.header&&eq(m.endpoints[0].argument_names,s.names));
  ok(part+" literal audit binders",as.binderText===s.binderText);
  ok(part+" literal audit application",audit.includes(m.module+"."+input[part].endpoint+" "+s.names.join(" ")));
  ok(part+" complete full axiom query",audit.endsWith("#print axioms "+m.module+"."+input[part].endpoint+"\n"));
  ok(part+" no proof shortcuts",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|Lean\.ofReduceBool/.test(source));
  ok(part+" type delimiters",U.balanced(s.source_type)&&U.balanced(as.source_type));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok(part+" retained bounded option "+option,source.includes(option));
 }
 ok("Generic Foundation-only import",eq([...built.generic_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ok("Actual exact two imports",eq([...built.actual_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdSixthFourteen",input.generic.module]));
 ok("Generic full literal conclusion",ga.returnType===g.returnType&&g.returnType===input.generic.conclusion.trim());
 ok("Actual original24 binders unchanged",a.binderText===p.binderText&&p.binderText===U.signature(input.accepted_original_source,"actual196_older_incoming_forks").binderText);
 ok("Actual whole parent type inverse",a.returnType===("("+p.returnType+") ∧\n"+input.actual.extra).trim());
 ok("Actual whole expanded audit inverse",aa.returnType===("("+pa.returnType+") ∧\n"+input.actual.audit_extra).trim());
 ok("Actual no new D5 or width caller premise",!a.binderText.includes("columnSum d L 5")&&!a.binderText.includes("13 ≤ N")&&!a.binderText.includes("17 ≤ L"));
 const oldExtra=input.parent_extra.trim(),marker="      ∃ (j k : Nat → Nat) (J K : Nat),\n",pos=oldExtra.indexOf(marker)+marker.length;
 const prefix=oldExtra.slice(0,pos),oldRows=oldExtra.slice(pos,-1).trim();
 ok("Same conclusion-side guards and witness prefix retained",input.actual.extra.trim().startsWith(prefix));
 ok("Entire prior J/K correlated record retained literally",input.actual.extra.includes("("+oldRows+") ∧"));
 ok("Returned growing M is inside same J/K witness",input.actual.extra.indexOf("∃ (m : Nat → Nat)")>input.actual.extra.indexOf("∃ (j k : Nat → Nat)"));
 ok("Actual correct t-8 canonical M",input.actual.extra.includes("Canonical (orbit 196 (t-8)) m N"));
 ok("Actual exact N-to-N+1 growing width",input.actual.extra.includes("K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L"));
 ok("Actual growing M clock retained",input.actual.extra.includes("carry (columnSum m N) N = 1"));
 ok("Actual SAME M-to-K pointwise join retained",input.actual.extra.includes("∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i"));
 const peer=JSON.parse(input.parent_peer);
 ok("Parent independent186+20 exact authority",peer.passed===186&&peer.findings_count===20&&pins(input.parent_source,peer.source)&&pins(input.parent_audit,peer.audit));
 for(const [name,raw,sha]of [
  ["Foundation",input.foundation,"8a865176625283648a8a20dd2411ed77670eb0a2"],
  ["OldestFiveIncomingFork",input.fork_source,"b86bc6d045313f30674ea7ec55da082d1db95c76"],
  ["Original accepted full24",input.accepted_original_source,"d067bee0694afb3281454df90e9d1fd12998c798"],
  ["Parent f77",input.parent_source,"ef75b0f03c403659821a2ea3bc271eb1e54510c5"],
  ["Growing helper provenance",input.helper_origin,"aad299f44891cd1d43a17f5b86b105f9aa3f2312"],
  ["Canonical and fork helper provenance",input.canonical_helper_origin,"07b0712321d30e9610e841741ba00cccd6b0b5dd"]
 ])ok("Exact supplied source "+name,H.textPin(raw).git_blob===sha);
 ok("Growing helper copied literally",U.decl(built.generic_source,"growing_fifth_pair")===U.decl(input.helper_origin,"growing_fifth_pair"));
 for(const name of ["canonical_next_columns","retained_fork_fourth"])ok("Actual helper copied literally "+name,U.decl(built.actual_source,name)===U.decl(input.canonical_helper_origin,name));
 ok("Growing helper keeps explicit delayed index",input.generic.helper.includes("have hindex : N-5 = N-1-4 := by omega")&&input.generic.helper.includes("backOutput q N 4"));
 ok("Generic seven arguments exact",eq(g.names,["m","N","hm","hN","hGrow","hFourth","hNext"]));
 ok("Generic exact weak domain",g.binderText.includes("(hN : 6 ≤ N)")&&g.binderText.includes("(hGrow : carry m N = 1)")&&g.binderText.includes("(hFourth : m 4 = 6 ∨ m 4 = 15)")&&g.binderText.includes("(hNext : nextColumns m N 5 = 12)"));
 ok("Generic carries are conclusions rather than free caller bits",!g.binderText.includes("backCarry")&&!g.binderText.includes("carry m 5")&&!g.binderText.includes("carry m 6"));
 ok("Generic both matched identities retained",g.returnType.includes("carry m 5 = backCarry m N 4")&&g.returnType.includes("carry m 6 = backCarry m N 5"));
 ok("Generic exact coefficient formula",g.returnType.includes("m 5 = 6 + 9 * backCarry m N 5"));
 ok("Generic preserves both sixth values",g.returnType.includes("(m 5 = 6 ∧ carry m 6 = 0 ∧ backCarry m N 5 = 0)")&&g.returnType.includes("(m 5 = 15 ∧ carry m 6 = 1 ∧ backCarry m N 5 = 1)"));
 ok("No M inner-back6 value invented",!g.returnType.includes("backCarry m N 6"));

 const s=built.actual_source;
 ok("Existing original branch projected without replacing parent",s.includes("have hParent := hCurrent.1.1.1")&&s.includes("obtain ⟨j0, J0, _hj0, hBranch⟩ := hParent.2.2"));
 ok("Same current J/K record retained before decomposition",s.includes("refine ⟨hA14, hE9, j, k, J, K, hRows, ?_⟩"));
 ok("Original older M witness and clocks destructured",s.includes("g0, m, G0, N, hg0, hm")&&s.includes("_hJ0Six, _hG0Six, hN9, _hJ0C, _hG0J0, hG0N, hLN"));
 ok("Exact same-time K identity uses canonical agreement",s.includes("(orbit 196 (t-7)) k g0 K G0 hk hg0"));
 ok("Actual growing width transported by equality",s.includes("have hKN : K = N+1 := hKG0.trans hG0N"));
 ok("Retained original source has exact width and time",input.accepted_original_source.includes("Canonical (orbit 196 (t-8)) h H")&&input.accepted_original_source.includes("G = H+1 ∧ L = H+4"));
 ok("Width uses actual J low6/back6",s.includes("j_sixth_width (columnSum j J) J (by omega) hJP hJLow6 hJBack6"));
 ok("Width helper uses prefix low4 and low5",input.actual.width_helper.includes("have hLow4 : carry q 4 = 0")&&input.actual.width_helper.includes("have hLow5 : carry q 5 = 0"));
 ok("Width helper only three necessary boundary values",input.actual.width_helper.includes("J = 10 ∨ J = 11 ∨ J = 12"));
 for(const [v,k,name]of [[10,4,"hTen"],[11,5,"hEleven"],[12,6,"hTwelve"]]){
  ok("Explicit overlap normalization J="+v,input.actual.width_helper.includes("rw ["+name+"] at hBackAt\n      change carry q "+k+" = 1 at hBackAt"));
  ok("Exact overlap arithmetic J="+v,v-6===k);
 }
 ok("Width contradictions are typed equalities",U.count(U.decl(s,"j_sixth_width"),"(by decide : (0 : Nat) ≠ 1)")===3);
 ok("No parity premise or parity theorem added",!/\bEven\b|\bOdd\b/.test(input.actual.width_helper));
 ok("Initial N12 and final N13/L17 derived internally",s.includes("have hN12 : 12 ≤ N := by omega")&&s.includes("have hN13 : 13 ≤ N := by")&&s.includes("have hL17 : 17 ≤ L := by omega"));
 ok("Explicit t-8 to t-7 normalization",s.includes("rw [show t-8+1 = t-7 by omega]"));
 ok("Actual canonical M-to-K edge",s.includes("canonical_next_columns (orbit 196 (t-8)) m k N K hm hkStep"));
 ok("K5=12 transported from the SAME new witness",s.includes("(hMK 5 (by omega)).trans hK12"));
 ok("Generic point called once",U.count(s,"OlderThirdGrowingSixth.growing_predecessor_of_twelve")===1);
 ok("Generic seven actual arguments exact",s.includes("(columnSum m N) N\n      (NormalizationBridge.canonical_admissible (orbit 196 (t-8)) m N hm)\n      (by omega) hmG hM4 hNext12"));
 ok("Original M returned directly",s.includes("exact ⟨m, N, hm, hKN, hLN, hN13, hL17, hMP, hmG, hMK, hPoint⟩"));
 ok("No predecessor selector introduced",!s.includes("Classical.choose")&&!s.includes("Classical.epsilon"));

 const tw=U.decl(s,"twelve_width_impossible"),tws=U.signature(s,"twelve_width_impossible");
 ok("Fixed12 obstruction is private",tw.startsWith("private theorem twelve_width_impossible"));
 ok("Fixed12 exact carrier arguments",eq(tws.names,["m","k","j","hm","hmGrow","hmCases","hMK6","hKLow6","hKNG","hKJ6","hJLow6","hJBack6"]));
 ok("Fixed12 obstruction concludes only False",tws.returnType==="False");
 ok("Fixed12 symmetry uses actual admissibility",tw.includes("have hMSym : m 6 = m 5 := hm.2.2.2.1 6 (by decide)"));
 ok("Fixed12 symmetry index",12-1-6===5);
 ok("Exact Foundation growing interior API",input.foundation.includes("theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)")&&input.foundation.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) ="));
 ok("Fixed12 growing emission is actual",tw.includes("next_column_overflow_interior m 12 6 (by decide) (by decide)\n    hm.2.2.2.1 hmGrow"));
 ok("Fixed12 all reflected indices explicitly reduced",tw.includes("change nextColumns m 12 6 + 10 * (carry m 7 + carry m 7) =\n    m 6 + m 5 + carry m 6 + carry m 6 at hEmit")&&12-6+1===7&&12-6===6);
 ok("Fixed12 uses both retained M5 cases",tw.includes("rcases hmCases with hSix | hFifteen")&&tw.includes("have hM7 : carry m 7 = 0")&&tw.includes("have hM7 : carry m 7 = 1"));
 ok("Fixed12 K6 is deduced as12",tw.includes("have hK6 : k 6 = 12 := by")&&tw.includes("rw [hMK6] at hEmit"));
 ok("Fixed13 nongrowing K central pair",tw.includes("have hKPair : nextColumns k 13 6 = output k 6 + output k 6")&&tw.includes("[nextColumns, hKNG, if_pos rfl, columnSum, reflected]")&&13-1-6===6);
 ok("Fixed13 actual K low6 is retained1",tw.includes("(hKLow6 : carry k 6 = 1)")&&tw.includes("have hKOutput : output k 6 = 3"));
 ok("Fixed13 J6 is derived from exact K-to-J edge",tw.includes("have hAt := hKJ6.symm.trans hKPair")&&tw.includes("have hJ6 : j 6 = 6"));
 ok("Fixed13 next J carry is computed from actual zero low6",tw.includes("change (j 6 + carry j 6) / 10 = 0")&&tw.includes("rw [hJ6, hJLow6]"));
 ok("Fixed13 reflected J carry is the SAME index7",tw.includes("have hJBackAt : carry j 7 = 1 := hJBack6")&&13-6===7);
 ok("Fixed13 final contradiction is typed",tw.includes('exact (by decide : (0 : Nat) ≠ 1) (hJ7.symm.trans hJBackAt)'));
 ok("Actual explicit K-to-J canonical time normalization",s.includes("rw [show t-7+1 = t-6 by omega]"));
 ok("Actual K-to-J join uses SAME returned J",s.includes("canonical_next_columns (orbit 196 (t-7)) k j K J hk hjStep"));
 ok("Actual fixed-width identities are derived internally",s.includes("have hNAt12 : N = 12 := by omega")&&s.includes("have hKAt13 : K = 13 := by omega")&&s.includes("have hJAt13 : J = 13 := by omega"));
 ok("Actual fixed-width admissibility normalized explicitly",s.includes("have hmAt12 : Admissible 12 (columnSum m N)")&&s.includes("simpa only [hNAt12] using"));
 ok("Actual fixed-width M cases project complete generic point",s.includes("rcases hPoint.2.2.2 with hSix | hFifteen")&&s.includes("Or.inl ⟨hSix.1, hSix.2.1⟩")&&s.includes("Or.inr ⟨hFifteen.1, hFifteen.2.1⟩"));
 ok("Actual fixed-width K growth and J-back indices normalized",s.includes("simpa only [hKAt13] using hkNG")&&s.includes("simpa only [hJAt13] using hJBack6"));
 ok("Fixed12 obstruction called once",U.count(s,"exact False.elim (twelve_width_impossible")===1);
 ok("Fixed12 all actual arguments mapped",s.includes("(columnSum m N) (columnSum k K) (columnSum j J)\n          hmAt12 hmGrowAt12 hmCases hMK6 hKLow6 hkNGAt13 hKJ6 hJLow6 hJBackAt13"));
 const fixed12=[];
 for(const [value,low6] of [[6,0],[15,1]]){
   const low7=Math.floor((value+low6)/10),K6=2*value+2*low6-20*low7;
   const Koutput=(K6+1)%10,J6=2*Koutput,J7=Math.floor(J6/10);
   const row={M5:value,M6:value,M_low6:low6,M_low7:low7,K6,K_low6:1,K_output6:Koutput,J6,J_low6:0,J_low7:J7,required_J_back6:1};
   fixed12.push(row);
   ok("Declared N12 M5="+value+" actual growing emission",K6===12&&K6+20*low7===2*value+2*low6);
   ok("Declared N12 M5="+value+" SAME nongrowing output",Koutput===3&&J6===6);
   ok("Declared N12 M5="+value+" index7 contradiction",J7===0&&row.required_J_back6===1&&13-6===7);
 }

 const line=/^def forkSources : List Word := (\[.*\])$/m.exec(input.fork_source);
 if(!line)throw Error("Exact existing fork table absent");
 const rows=JSON.parse(line[1]);
 ok("Existing sixteen fork rows only",rows.length===16);
 rows.forEach((r,i)=>ok("Existing fork index4 projection "+i,r.length===5&&(r[4]===6||r[4]===15)));
 const algebra=[
  {m4:6,c5:0,b4:0,m5:6,c6:0,b5:0},
  {m4:6,c5:0,b4:0,m5:15,c6:1,b5:1},
  {m4:15,c5:1,b4:1,m5:6,c6:0,b5:0},
  {m4:15,c5:1,b4:1,m5:15,c6:1,b5:1}
 ];
 for(let i=0;i<algebra.length;i++){const r=algebra[i];
  ok("Declared matched row"+i+" has exact delayed output12",(r.m5+r.c5)%10+(r.m4+r.b5)%10===12);
  ok("Declared matched row"+i+" exact low carries",Math.floor(r.m4/10)===r.c5&&Math.floor((r.m4+1)/10)===r.c5&&Math.floor((r.m5+r.c5)/10)===r.c6);
  ok("Declared matched row"+i+" exact back5 for either actual inner bit",Math.floor(r.m5/10)===r.b5&&Math.floor((r.m5+1)/10)===r.b5);
  ok("Declared matched row"+i+" exact sixth formula",r.m5===6+9*r.b5&&r.c6===r.b5&&r.c5===r.b4);
 }
 ok("Both index4 cases give same joined constant",12+9*0-6===6&&12+9*1-15===6);
 ok("Off-diagonal c6=1,b5=0 violates output<=9",16>9);
 ok("Off-diagonal c6=0,b5=1 violates nonnegative back output",5+1<10);
 ok("No new model search or execution",input.scope.new_model_search===false&&input.scope.native===0&&input.scope.host===0&&input.scope.provider_original===0&&input.scope.controller===0&&input.scope.refs===0);

 const fix=input.audit_correction;
 ok("Audit-only original packet bound",fix.original_packet.git_blob==="8fb22d04cc4a4dc341e9b3dd970d1645c427007f");
 ok("Audit-only exact16 row source literal",fix.exact_new_span==="wordPrefix (columnSum m N) 5 ∈ "+/^def forkSources : List Word := (\[.*\])$/m.exec(input.fork_source)[1]);
 ok("Audit-only actual extra inverse",U.one(input.actual.audit_extra,fix.exact_new_span,fix.exact_old_span,"audit inverse")===input.actual.extra);
 ok("Audit-only original raw audit inverse",H.textPin(U.one(built.actual_audit,fix.exact_new_span,fix.exact_old_span,"whole audit inverse")).git_blob===fix.original_audit.git_blob);
 ok("Audit-only actual source unchanged",H.textPin(built.actual_source).git_blob==="5f5bc7468821cf7c5b89569ed8e6ca5285811832");
 ok("Audit-only generic source unchanged",H.textPin(built.generic_source).git_blob==="cd902b7736b7387bddf31e0886cc85fd112e7d35");
 ok("Audit-only generic audit unchanged",H.textPin(built.generic_audit).git_blob==="3d19628b95ebf98bafc0bff05b91a0648c172a60");
 ok("Audit-only no remaining named fork table in imported audit",!built.actual_audit.includes("OldestFiveIncomingFork.forkSources"));
 ok("Audit-only public statement still uses unchanged definition",a.returnType.includes(fix.exact_old_span));
 ok("Audit correction is static review history, not native failure",fix.native_failure===false&&fix.source_public_types_changed===false&&fix.source_bodies_changed===false&&fix.generic_audit_changed===false);

 const findings=[
 {id:1,topic:"Witness roles",finding:"The accepted older branch supplies M at t-8 with width N>=9, growth, and K at t-7 with width N+1; L=N+4. M is not the current H row at t-5."},
 {id:2,topic:"Public scopes",finding:"The generic point has exactly7 hypotheses including admissibility,6<=N,growth,index4 value6-or15 and actual sixth output12. The actual caller keeps all24 original binders."},
 {id:3,topic:"Whole parent",finding:"The entire f77 source conclusion and expanded imported audit are retained. Its guarded J/K record is also copied literally inside the new witness before adjoining M."},
 {id:4,topic:"Canonical identity",finding:"The f77 K witness and the original older K witness are identified by canonical agreement at the same t-7 time. The retained original M then maps directly to that SAME returned K."},
 {id:5,topic:"Delayed emission",finding:"The copied growing_fifth_pair is literal provenance from aad299. Its explicit N-5=N-1-4 normalization gives K5=outputM5+backOutputM4."},
 {id:6,topic:"First matched cut",finding:"M4=6 or15 fixes both lowM5 and backM4 to0 or1 respectively. Their equality is derived, not supplied as a public premise."},
 {id:7,topic:"Sixth equation",finding:"The low/reflected equations and K5=12 imply M5+backM5=6+10*lowM6 in either M4 case."},
 {id:8,topic:"Second matched cut",finding:"The reflected M5 equation excludes the two unequal binary choices, so lowM6=backM5 and M5=6+9*backM5."},
 {id:9,topic:"Two predecessor alternatives",finding:"The actual predecessor has M5=6 with lowM6=backM5=0, or M5=15 with both1. Both alternatives remain available."},
 {id:10,topic:"Unfixed inner carry",finding:"No value is assigned to M-back6. It is not identified with K-back6 or another row's carry."},
 {id:11,topic:"Existing source fork",finding:"Only the index4 projection of the accepted sixteen fork rows is used. No new predecessor enumeration or model search is performed."},
 {id:12,topic:"Carry overlap",finding:"J's retained prefix gives lowJ4=lowJ5=0; f77 gives lowJ6=0 and backJ6=1. These are actual SAME-row cuts."},
 {id:13,topic:"Width boundary normalization",finding:"For J widths10,11,12, backJ6 is explicitly rewritten to lowJ4,lowJ5,lowJ6. Each gives a typed0=1 contradiction."},
 {id:14,topic:"Derived room",finding:"The original N>=9 and J=N+1 give J>=10. Three carry overlaps first give N>=12. The separate actual N=12 contradiction strengthens this to N>=13 and L>=17, with no new caller premise."},
 {id:15,topic:"Inherited alternatives",finding:"Both F5=6 and15 correlated sixth rows remain literal in the new J/K witness; neither is discarded to obtain the predecessor or width restriction."},
 {id:16,topic:"Conditional domain",finding:"The actual strengthening keeps r=6,D5=14 and the exact third H-prefix on the conclusion side. Other retained branches remain unchanged."},
 {id:17,topic:"Source provenance",finding:"One generic and two actual private helpers are literal copies; new work consists of the local matched implication, three carry-index collisions, and the fixed N=12 SAME-edge contradiction."},
 {id:18,topic:"Width12 obstruction",finding:"At N=12, actual M symmetry gives M6=M5. Both retained matched M5 cases emit K6=12. Nongrowing width13 with K-low6=1 then emits J6=6."},
 {id:19,topic:"Final reflected contradiction",finding:"J-low6=0 and J6=6 give J-low7=0, whereas the retained J-back6=1 at width13 is exactly J-low7. The proof uses actual canonical K-to-J transport and explicit width rewrites."},
 {id:20,topic:"Audit-only correction",finding:"Independent review identified one fresh named fork table in the appended imported type. It is replaced by the exact existing sixteen-row literal. The inverse recovers the original complete audit, and both sources/public types and the generic audit remain byte-exact."},
 {id:21,topic:"Verification limit",finding:"Author source/data validation only. Parent f77 has separate186+20 source review; this new pair still needs independent review and native verification."}
 ];
 return{schema:"p196-third-growing-predecessor-author-checks-v1",status:"PASS_AUTHOR_SOURCE_DATA_NATIVE_PENDING",checks,passed:checks.length,failed:0,findings_count:findings.length,findings,
 generic:{module:input.generic.module,source:H.textPin(built.generic_source),audit:H.textPin(built.generic_audit),arguments:7},
 actual:{module:input.actual.module,source:H.textPin(built.actual_source),audit:H.textPin(built.actual_audit),arguments:24},
 full_endpoint_table:[...built.generic_metadata.endpoints,...built.actual_metadata.endpoints],
 declared_coefficient_rows:algebra,fixed_width12_declared_cases:fixed12,scope:input.scope};
}
