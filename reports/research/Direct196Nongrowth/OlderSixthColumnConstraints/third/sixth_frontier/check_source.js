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
 function ok(name,passed,evidence){checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function strip(s){s=s.trim();while(s[0]==="("){let d=0,e=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(d===0){e=i;break;}}}if(e!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function conj(s){s=strip(s);let p=0,b=0;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;if(s[i]===")")p--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="∧"&&!p&&!b)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No outer conjunction");}
 function project(s,path){for(const p of path)s=conj(s)[p-1];return strip(s);}
 function auditSig(s){s=s.replace(/^example/m,"theorem audit_binding");return U.signature(s.slice(0,s.lastIndexOf(":="))+" := by\n skip\n","audit_binding");}
 function literal(source,name){
  let pos=source.indexOf("def "+name);pos=source.indexOf(":=",pos);pos=source.indexOf("[",pos);
  function ws(){while(/\s/.test(source[pos]||"")&&pos<source.length)pos++;}
  function read(){ws();let c=source[pos];if(c==="["||c==="("){const end=c==="["?"]":")";pos++;const a=[];ws();while(source[pos]!==end){a.push(read());ws();if(source[pos]===","){pos++;ws();}else if(source[pos]!==end)throw Error("Literal separator");}pos++;return a;}const m=/^\d+/.exec(source.slice(pos));if(!m)throw Error("Nonliteral table");pos+=m[0].length;return Number(m[0]);}
  return read();
 }
 const gs=U.signature(built.generic_source,input.generic.endpoint),as=U.signature(built.actual_source,input.actual.endpoint);
 const ga=auditSig(built.generic_audit),aa=auditSig(built.actual_audit);
 const ps=U.signature(input.parent_source,"actual196_older_six_thirteen_excluded"),pa=auditSig(input.parent_audit);
 const peer=JSON.parse(input.parent_review);
 for(const key of ["generic_source","generic_audit","actual_source","actual_audit"])ok("Exact "+key,eq(H.textPin(built[key]),input.expected[key]),H.textPin(built[key]));
 ok("Complete current parent identity",H.textPin(input.parent_source).git_blob==="07b0712321d30e9610e841741ba00cccd6b0b5dd");
 ok("Complete parent audit identity",H.textPin(input.parent_audit).git_blob==="50761825dceb92380a30e5650f4882e73aa1399e");
 ok("Genuine independent parent report identity",H.textPin(input.parent_review).git_blob==="33eae24e7d1a6246459d49370a844e66566aca33");
 ok("Parent independent result is source-only 164",peer.passed===164&&peer.failed===0&&peer.scope.native===0);
 ok("Peer binds exact parent source",eq(peer.source,H.textPin(input.parent_source)));
 ok("Peer binds exact parent audit",eq(peer.audit,H.textPin(input.parent_audit)));
 ok("Accepted OlderForks exact source",H.textPin(input.accepted_parent_source).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798");
 ok("Accepted source actual path is exact module",input.accepted_parent_binding.path.endsWith("/ActualElevenOlderIncomingForks.lean"));
 ok("Accepted source correction retains full24",input.accepted_parent_binding.argument_count===24);
 ok("Foundation exact supplied source",H.textPin(input.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ok("Accepted TwoRank exact supplied source",H.textPin(input.two_rank).git_blob==="8cf6490d54ae995a1fa09c303dc949511e426189");
 ok("Generic endpoint has24 explicit arguments",gs.names.length===24);
 ok("Generic binders preserved by complete literal audit",gs.binderText===ga.binderText);
 ok("Actual endpoint has original24 arguments",as.names.length===24&&eq(as.names,ps.names));
 ok("Actual original binder bytes unchanged",as.binderText===ps.binderText);
 ok("Actual audit original binder bytes unchanged",aa.binderText===pa.binderText);
 ok("Actual source entire parent inverse",strip(conj(as.returnType)[0])===strip(ps.returnType));
 ok("Actual audit entire parent inverse",strip(conj(aa.returnType)[0])===strip(pa.returnType));
 ok("Actual new conclusion exact intended guard",strip(conj(as.returnType)[1])===strip(input.actual.extra));
 ok("Generic has only Foundation import",eq([...built.generic_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ok("Actual imports exact current parent and new point",eq([...built.actual_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderSixThirteenExclusion",input.generic.module]));
 for(const [name,source,audit,meta,sig] of [
  ["generic",built.generic_source,built.generic_audit,built.generic_metadata,gs],
  ["actual",built.actual_source,built.actual_audit,built.actual_metadata,as]]) {
  ok(name+" has exactly one public theorem",(source.match(/^theorem /gm)||[]).length===1);
  ok(name+" has one full imported example",(audit.match(/^example/gm)||[]).length===1);
  ok(name+" has one endpoint axiom query",(audit.match(/^#print axioms /gm)||[]).length===1);
  ok(name+" source policy",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|Lean\.ofReduceBool|set_option\s+(?:maxHeartbeats|maxRecDepth)\s+0\b/.test(source));
  ok(name+" complete type delimiters",U.balanced(sig.source_type));
  ok(name+" explicit DecimalZeroGap lexical scope",/^open .*DecimalZeroGap/m.test(source)&&/^open .*DecimalZeroGap/m.test(audit));
  ok(name+" metadata source matches actual",eq(meta.source,H.textPin(source)));
  ok(name+" metadata audit matches actual",eq(meta.audit,H.textPin(audit)));
  ok(name+" metadata full header matches actual",meta.endpoints[0].complete_public_header===sig.header);
  ok(name+" metadata full argument names",eq(meta.endpoints[0].argument_names,sig.names));
  ok(name+" exact full audit application",audit.includes(meta.endpoints[0].fully_qualified_name+" "+sig.names.join(" ")));
  ok(name+" source-only status",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native===0&&meta.host===0&&meta.refs===0&&meta.provider_original===0);
 }
 ok("Generic SixthProfile fully expanded in audit",!/\b(?:SixthProfile|PublicSixthProfile)\b/.test(built.generic_audit));
 ok("Actual PublicSixthProfile fully expanded in audit",!/\bPublicSixthProfile\b/.test(built.actual_audit));
 ok("Exact literal nongrowing helper copy",U.decl(built.generic_source,"nongrowing_pair")===U.decl(input.nongrowing_helper_authority,"nongrowing_pair"));
 ok("Exact literal canonical edge helper copy",U.decl(built.actual_source,"canonical_next_columns")===U.decl(input.parent_source,"canonical_next_columns"));
 ok("No new selected witness or finite model import",!/\bcanonical_exists\b|\bFin\s+18\b|\bWalk\b|\bClose\b/.test(built.actual_source));
 ok("Exactly one current-parent application",U.count(built.actual_source,"ActualElevenOlderSixThirteenExclusion.actual196_older_six_thirteen_excluded")===1);
 ok("Exactly one new physical-point application",U.count(built.actual_source,"OlderThirdBranchSixthFrontier.third_prefix_sixth_frontier")===1);
 ok("Actual guard does not assume D5 or Seventh",!/\bSeventh\b|columnSum d L 5/.test(input.actual.proof+input.actual.extra));
 ok("Generic F4=17 remains an explicit required argument",gs.binderText.includes("(hf4 : f 4 = 17)"));
 ok("Current r6 retained only as a conclusion guard",input.actual.extra.trim().startsWith("(r = 6 →")&&!as.binderText.includes("r = 6"));
 ok("H8 prefix retained only as a conclusion guard",input.actual.extra.includes("wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"));
 const older=conj(ps.returnType)[0];
 const ap=project(older,[1,1,1,2,1]);
 const quad=project(older,[1,2,2,1]);
 const holder=project(older,[1,1,2,1]);
 ok("Original A-prefix projection exact",ap==="wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7]");
 ok("Original retained quadruple projection exact",quad.endsWith("∈ ActualElevenTwoRankRefinedClock00111.retainedQuadruples"));
 ok("Original width and nongrowth projection exact",holder.startsWith("6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧")&&holder.includes("carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0"));
 ok("Internal time bound from retained13 and numeric bound",project(older,[2,1])==="13 ≤ L"&&input.actual.proof.includes("have ht19 : 19 ≤ t := by omega")&&input.actual.proof.includes("numeric196_width_bounds t"));
 const table=literal(input.two_rank,"retainedQuadruples");
 ok("Only existing11 table entries inspected",table.length===11);
 const ap6=[9,16,11,9,13],hp8=[4,14,2,16,8];
 const selected=table.filter(row=>eq(row[0],ap6)&&eq(row[3],hp8));
 ok("Exact r6/H8 correlated row selected",eq(selected,[[ap6,[18,16,13,5,17],[9,8,6,12,18],hp8]]));
 for(let i=0;i<table.length;i++){
  const row=table[i];
  ok("Retained table implication "+i,!(eq(row[0],ap6)&&eq(row[3],hp8))||(eq(row[1],[18,16,13,5,17])&&eq(row[2],[9,8,6,12,18])));
 }
 const rows=[
  {v:"k",V:"K",prefix:[1,3,10,13,11],low:[1,1],next4:4,back5:1},
  {v:"j",V:"J",prefix:[2,7,1,8,4],low:[0,0],next4:8,back5:0},
  {v:"h",V:"H",prefix:[4,14,2,16,8],low:[1,0],next4:18,back5:1},
  {v:"g",V:"G",prefix:[9,8,6,12,18],low:[1,1],next4:17,back5:0}
 ];
 for(const row of rows){
  let c=0,cs=[0];for(const n of row.prefix){c=Math.floor((n+c)/10);cs.push(c);}
  const out4=(row.prefix[4]+cs[4])%10,backOut4=row.next4-out4;
  const numerator=row.prefix[4]+row.back5-backOut4;
  ok(row.V+" actual prefix low4/low5",eq([cs[4],cs[5]],row.low));
  ok(row.V+" fourth reflected equation exact",numerator===0||numerator===10,{output4:out4,backOutput4:backOut4,backCarry4:numerator/10,backCarry5:row.back5});
  ok(row.V+" fifth column normalization explicit",built.generic_source.includes("change output "+row.v+" 5 + 10 * carry "+row.v+" 6"));
  ok(row.V+" zero/add/multiplication normalization present",built.generic_source.includes("simpa only [h"+row.V+"Back5, Nat.mul_one, Nat.mul_zero, Nat.add_zero]"));
 }
 const normalized=s=>s.replace(/\s+/g,"");
 ok("H5 low-bound and high-bound retained",normalized(ga.returnType).includes("9≤(h5)∧(h5)≤14"));
 ok("First nine boundary retained",normalized(input.generic.definitions).includes("x=11∧y=4∧z=9∧w=9∧v=9"));
 ok("Second nine wrap retained without exclusion",normalized(input.generic.definitions).includes("v+8*bh=17+bg∧lh=1∧lg=bh"));
 ok("Explicit arithmetic has three x cases only",input.generic.arithmetic.includes("x = 11 ∨ x = 12 ∨ x = 13")&&!/interval_cases|fin_cases/.test(input.generic.arithmetic));
 ok("Current full24 counterfamily r7/r8 remains in whole parent",as.returnType.includes("5 ≤ r")===false&&as.binderText.includes("(hr1 : r ≤ 8)")&&as.returnType.includes("columnSum b B 4 = 13 →"));
 const findings=[
  "The exact r=6/H8 guarded projection uses the existing11 retained quadruples; no new table search is executed.",
  "All24 actual public binder bytes and the complete preceding parent conclusion are exact inverse recoveries.",
  "All24 generic arguments bind actual same-width rows, four nongrowing edges, four retained prefixes, and F4=17.",
  "Actual width and time facts follow from the SAME retained canonical witnesses; no new canonical witness is selected.",
  "The actual proof copies one literal canonical edge helper; the generic copies one literal nongrowing-definition helper.",
  "Fourth-column equations produce actual low/back5 cuts K(1,1),J(0,0),H(0,1),G(1,0).",
  "Sixth-column reasoning is a linear carry argument with three K5 cases; no width or scalar assignment census is used.",
  "K5 is11..13, J5 is4..7, and H5 is9..14.",
  "The K5=11 boundary retains H5=G5=F5=9.",
  "The K5=12 family retains all four correlated actual reflected carry bits.",
  "The K5=13 family retains the G5=F5=9 wrap and the F5=17/18 alternatives.",
  "The public projection uses only original H/G/F functions and actual carry6 values; no fresh existential older row is asserted.",
  "The full r7/r8 parent cases remain; the F4=17 premise is not weakened to F4=18.",
  "No D5=14, Seventh-prefix, fixed18 witness, center, or global actual196 exclusion is assumed.",
  "Both literal audits expand every newly introduced profile and preserve the entire prior imported example type.",
  "Data checks and construction reproduction are not Lean elaboration, kernel verification, native acceptance, or performance evidence."
 ];
 return {schema:"p196-older-third-sixth-frontier-author-review-v1",status:"PASS_SOURCE_DATA_CONSTRUCTION_NATIVE_PENDING",
  author:"/root/support_witness_lean",checks,passed:checks.length,failed:0,findings_count:findings.length,findings,
  generic:{module:input.generic.module,source:H.textPin(built.generic_source),audit:H.textPin(built.generic_audit),full_endpoints:1,arguments:24},
  actual:{module:input.actual.module,source:H.textPin(built.actual_source),audit:H.textPin(built.actual_audit),full_endpoints:1,arguments:24},
  parent_review:input.authorities.parent_source_review,scope:{host:0,native:0,provider_original:0,refs:0,new_model_search:0},selected_table_rows:selected};
};
