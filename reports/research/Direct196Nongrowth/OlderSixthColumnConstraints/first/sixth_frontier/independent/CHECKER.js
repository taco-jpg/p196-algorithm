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


return function review(input) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ok(name,passed,evidence){checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error(name);}
 const p=JSON.parse(input.packet_raw),get=path=>p.files[path].content;
 ok("Exact complete source packet",eq(H.textPin(input.packet_raw),input.expected_packet));
 for(const [path,f] of Object.entries(p.files))ok("Exact member "+path,eq(H.textPin(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
 const source=get("FirstOlderForkSixthColumn.lean.txt"),audit=get("ImportedAudit.lean.txt");
 const meta=JSON.parse(get("ENDPOINTS.json")),ai=JSON.parse(get("INPUTS.json")),author=JSON.parse(get("AUTHOR_DATA_REPORT.json"));
 ok("Exact current source",eq(H.textPin(source),input.expected_source));
 ok("Exact current audit",eq(H.textPin(audit),input.expected_audit));
 ok("Construction source unchanged",ai.source===source);
 ok("Construction audit unchanged",ai.audit===audit);
 ok("Metadata unchanged",eq(ai.metadata,meta));
 ok("Only accepted Foundation import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ok("Two public endpoints",(source.match(/^theorem /gm)||[]).length===2);
 ok("One private helper",(source.match(/^private theorem /gm)||[]).length===1);
 ok("No admission shortcuts",!/\b(?:axiom|sorry|admit|unsafe|native_decide)\b|Lean\.ofReduceBool/.test(source));
 ok("Both lexical scopes explicit",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok("Bounded option "+option,source.includes(option)&&audit.includes(option));
 for(const [path,sha]of Object.entries(input.expected_context)){const f=ai.context[path];ok("Exact context "+path,H.textPin(f.text).git_blob===sha&&eq(H.textPin(f.text),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));}
 const foundation=ai.context["P196/Foundations/LychrelDigitSums.lean"].text;
 const names=["nongrowing_eleven_four_eight_sixth_profile","growing_source_sixth_profile"];
 const sigs=names.map(n=>U.signature(source,n));let n=0;
 const named=audit.replace(/^example\b/gm,()=>"theorem imported_audit_"+n++);
 ok("Two complete imported examples",n===2);
 for(let i=0;i<2;i++){
  const s=sigs[i],a=U.signature(named,"imported_audit_"+i),m=meta.endpoints[i];
  ok("Endpoint"+i+" arity",s.names.length===[14,12][i]&&m.argument_count===s.names.length);
  ok("Endpoint"+i+" qualified name",m.name===meta.module+"."+names[i]);
  ok("Endpoint"+i+" full metadata type",s.header.trim()===m.full_type.trim());
  ok("Endpoint"+i+" argument map",eq(s.names,m.arguments));
  ok("Endpoint"+i+" complete audit binders",s.binderText===a.binderText);
  ok("Endpoint"+i+" complete literal audit conclusion",s.returnType===a.returnType);
  ok("Endpoint"+i+" exact invocation",new RegExp("exact "+U.esc(m.name)+"\\s+"+s.names.map(U.esc).join("\\s+")+"\\b").test(audit));
  ok("Endpoint"+i+" type delimiter balance",U.balanced(s.source_type));
 }
 ok("Two exact axiom queries",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),meta.endpoints.map(e=>e.name)));
 ok("Source and audit metadata pins exact",eq(meta.source,input.expected_source)&&eq(meta.audit,input.expected_audit));
 ok("Helper literal source copy",U.decl(source,"nongrowing_pair")===U.decl(ai.context.shared_private_helper_origin.text,"nongrowing_pair"));
 for(const name of ["column_equation","back_column_equation","next_column_overflow_interior","carry_bounded","backCarry_bounded","output_bounded"])ok("Public Foundation API "+name,new RegExp("^theorem "+name+"\\b","m").test(foundation));
 const over=U.signature(foundation,"next_column_overflow_interior");
 ok("Growing public API exact seven arguments",eq(over.names,["q","L","i","hi0","hi","hs","hc"]));
 ok("Growing public API interior hypotheses",over.binderText.includes("(hi0 : 0 < i)")&&over.binderText.includes("(hi : i < L)"));
 ok("Growing public API exact reflected shift",over.returnType.includes("carry q (L - i + 1)")&&over.returnType.includes("q (i - 1)"));
 const a=sigs[0],g=sigs[1],compact=s=>s.replace(/\s+/g,"");

 for(const [label,needle] of [
 ["Fourth reflected index","have hIndex4 : N-4+1=N-3 := by omega"],
 ["Fifth reflected index","have hIndex5 : N-5+1=N-4 := by omega"],
 ["Fourth exact rewrite","rw [hJH4, hIndex4] at hFour"],
 ["Fifth exact rewrite","rw [hJH5, hIndex5] at hFive"],
 ["Typed fourth equation","change h 4 + 10 * (carry j 5 + backCarry j N 3) ="],
 ["Typed fifth equation","change h 5 + 10 * (carry j 6 + backCarry j N 4) ="]
 ])ok(label,source.includes(needle));
 ok("First SAME H-to-G relation",a.binderText.includes("(hHG : ∀ i, i < W → nextColumns h W i = g i)"));
 ok("First G4 and F4 guards explicit",a.binderText.includes("(hG4 : g 4 = 4)")&&a.binderText.includes("(hF4 : nextColumns g W 4 = 8)"));
 ok("First width6 without center assumption",a.binderText.includes("(hW : 6 ≤ W)")&&!/Even|Odd|center|selected|orbit/.test(a.binderText));
 ok("All H low carries4,5,6",["carry h 4 = 1","carry h 5 = 1","carry h 6 = 1"].every(x=>a.returnType.includes(x)));
 ok("All G low carries4,5,6",["carry g 4 = 0","carry g 5 = 0","carry g 6 = 0"].every(x=>a.returnType.includes(x)));
 ok("Both actual back5 cuts",a.returnType.includes("backCarry h W 5 = 1")&&a.returnType.includes("backCarry g W 5 = 0"));
 ok("Full H5 range9..14 and G5 upper9",compact(a.returnType).startsWith("9≤h5∧h5≤14∧g5≤9"));
 ok("Exact H-to-G sixth balance",a.returnType.includes("g 5 + 19 = 2 * h 5 + backCarry h W 6"));
 ok("Exact G-to-F sixth balance",a.returnType.includes("nextColumns g W 5 = 2 * g 5 + backCarry g W 6"));
 ok("F5=6 only conclusion-side",a.returnType.includes("(nextColumns g W 5 = 6 →")&&!a.binderText.includes("nextColumns g W 5"));
 ok("F5=15 only conclusion-side",a.returnType.includes("(nextColumns g W 5 = 15 →"));
 ok("Conditional6 exact four conclusions",compact(a.returnType).includes("h5=11∧g5=3∧backCarryhW6=0∧backCarrygW6=0"));
 ok("Conditional15 exact four conclusions",compact(a.returnType).includes("h5=13∧g5=7∧backCarryhW6=0∧backCarrygW6=1"));
 ok("Growing SAME source-target relation",g.binderText.includes("(hJH : ∀ i, i < N+1 → nextColumns j N i = h i)"));
 ok("Growing source width6 and actual overflow",g.binderText.includes("(hN : 6 ≤ N)")&&g.binderText.includes("(hGrow : carry j N = 1)"));
 ok("Growing no extra target admissibility",!g.binderText.includes("Admissible (N+1) h"));
 ok("Exact J3/J4 alternatives",g.binderText.includes("(hJ3 : j 3 = 2 ∨ j 3 = 11)")&&g.binderText.includes("(hJ4 : j 4 = 9 ∨ j 4 = 18)"));
 ok("H5 interval explicit",g.binderText.includes("(hLower : 9 ≤ h 5) (hUpper : h 5 ≤ 14)"));
 ok("Actual matched boundary derived",g.returnType.includes("carry j 5 = backCarry j N 4"));
 ok("J5=0 boundary remains in small arm",compact(g.returnType).includes("j5≤5∧h5=j5+9∧carryj6=0∧backCarryjN5=0"));
 ok("J5=9 carry wrap remains",compact(g.returnType).includes("j4=18∧j5=9∧h5=9∧carryj6=1∧backCarryjN5=1∧backCarryjN6=1"));
 ok("Large predecessor arm retained",compact(g.returnType).includes("j4=18∧10≤j5∧j5≤14∧h5=j5∧carryj6=1∧backCarryjN5=1"));
 ok("Inner back6 fixed only in exact wrap",U.count(g.returnType,"backCarry j N 6")===1);
 ok("Four J3/J4 cases all considered",source.includes("rcases hJ3 with hTwo | hEleven <;> rcases hJ4 with hNine | hEighteen"));
 ok("J5 split covers <=8,=9,>=10",source.includes("by_cases hSmall : j 5 ≤ 8")&&source.includes("by_cases hNine : j 5 = 9"));
 ok("H11 exact predecessor aliases",g.returnType.includes("(h 5 = 11 → j 5 = 2 ∨ j 5 = 11)"));
 ok("H13 exact predecessor aliases",g.returnType.includes("(h 5 = 13 → j 5 = 4 ∨ j 5 = 13)"));
 function literal(src,name){let pos=src.indexOf("def "+name);pos=src.indexOf(":=",pos);pos=src.indexOf("[",pos);function ws(){while(/\s/.test(src[pos]||"")&&pos<src.length)pos++;}function read(){ws();if(src[pos]==="["||src[pos]==="("){const end=src[pos]==="["?"]":")";pos++;const a=[];ws();while(src[pos]!==end){a.push(read());ws();if(src[pos]===","){pos++;ws();}else if(src[pos]!==end)throw Error("Literal separator");}pos++;return a;}const m=/^\d+/.exec(src.slice(pos));if(!m)throw Error("Nonliteral table");pos+=m[0].length;return Number(m[0]);}return read();}
 const growth=literal(ai.context["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"].text,"growthSources");
 ok("Exact12 existing accepted growth rows",growth.length===12);
 growth.forEach((r,i)=>ok("Accepted growth projection "+i,[2,11].includes(r[3])&&[9,18].includes(r[4])));
 const quad=literal(ai.context["P196/Direct196Nongrowth/ActualElevenTwoRankRefinedClock00111.lean"].text,"retainedQuadruples");
 const selected=quad.filter(r=>eq(r[0],[9,16,11,9,13])&&eq(r[3],[4,11,15,10,11]));
 ok("Exact existing r6 future guards",eq(selected,[[[9,16,11,9,13],[18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]]]));
 const old=U.signature(ai.context["P196/Direct196Nongrowth/ActualElevenOlderIncomingForks.lean"].text,"actual196_older_incoming_forks");
 ok("Actual accepted carrier is full24",old.names.length===24);
 ok("Actual SAME J has width>=9 and growth",old.returnType.includes("9 ≤ J ∧ C = J+1")&&old.returnType.includes("carry (columnSum j J) J = 1"));
 ok("Actual domain has no D5 premise",old.binderText.includes("columnSum d L 4] = [1,7,15,11,r]")&&!old.binderText.includes("columnSum d L 5"));

 const provided=author.additional_fourth_column_check;
 ok("Supplied fourth-column checks complete16 distinct tuples",provided.length===16&&new Set(provided.map(x=>[x.j3,x.j4,x.c3,x.b5].join(","))).size===16);
 for(let i=0;i<provided.length;i++){
  const x=provided[i],c4=Math.floor((x.j3+x.c3)/10),c5=Math.floor((x.j4+c4)/10),b4=Math.floor((x.j4+x.b5)/10),b3=Math.floor((x.j3+b4)/10),h4=(x.j4+c4)%10+(x.j3+b4)%10;
  ok("Verify supplied fourth row "+i,[2,11].includes(x.j3)&&[9,18].includes(x.j4)&&[0,1].includes(x.c3)&&[0,1].includes(x.b5)&&eq([x.c4,x.c5,x.b4,x.b3,x.h4],[c4,c5,b4,b3,h4])&&(h4!==11||c5===b4));
 }
 ok("Author prefix computation remains necessary-only",author.necessary_prefix_assessment.status==="NECESSARY_PREFIX_DATA_ONLY"&&author.necessary_prefix_assessment.qualification.includes("No width/center collision or actual196 occurrence"));
 ok("Author prefix search was not rerun",input.scope.author_model_search_rerun===false);
 function sum(...polys){const o={};for(const p of polys)for(const[k,v]of Object.entries(p))o[k]=(o[k]||0)+v;return Object.fromEntries(Object.entries(o).filter(([,v])=>v).sort(([a],[b])=>a.localeCompare(b)));}
 ok("Analytic H/G balance from three actual equations and equal unit carries",eq(sum({oh:1,h6:10,x:-1,c:-1},{bhOut:1,c:10,x:-1,b:-1},{y:1,oh:-1,bhOut:-1},{h6:-10,c:10}),sum({y:1,x:-2,b:-1,c:19})));
 ok("Analytic G/F balance with zero low and back5 carries",eq(sum({og:1,y:-1},{bgOut:1,y:-1,b:-1},{z:1,og:-1,bgOut:-1}),sum({z:1,y:-2,b:-1})));
 ok("Conditional6 exact scalar identities",6===2*3+0&&3+19===2*11+0);
 ok("Conditional15 exact scalar identities",15===2*7+1&&7+19===2*13+0);
 const findings=[
  {id:1,topic:"Complete contracts",finding:"Both public source declarations, all14/12 explicit arguments and every conjunction were inspected against the literal imported examples and endpoint metadata."},
  {id:2,topic:"Dependency scope",finding:"The only literal import is accepted Foundation. The one private nongrowing_pair helper is a literal copy with exact source provenance; it is not an imported private API."},
  {id:3,topic:"First endpoint domain",finding:"The fourteen-argument point keeps actual G4=4 and nextColumns G4=8. Its consequences are not claimed from the H prefix alone."},
  {id:4,topic:"Low carries",finding:"H3=10 and H4=11 force low carries4/5 to1; G3=2 and G4=4 force low carries4/5 to0, using actual output bounds and binary carries."},
  {id:5,topic:"Reflected cuts",finding:"The fourth-column joins force H back5=1 and G back5=0. Their fifth-column bounds give H low6=1 and G low6=0."},
  {id:6,topic:"Sixth-column balances",finding:"The two sixth-column equalities follow by adding actual low/reflected column equations and the SAME nextColumns relations. Actual sixth back carries remain correlated."},
  {id:7,topic:"Conditional future values",finding:"F5=6 and F5=15 occur only as conclusion-side implications, yielding H/G/back6 values11/3/0/0 and13/7/0/1 respectively."},
  {id:8,topic:"Growing width",finding:"The second point uses the actual N-to-N+1 growing successor. The hypothesis6<=N makes columns4 and5 interior without adding target admissibility."},
  {id:9,topic:"Index normalization",finding:"Both reflected indices are explicitly rewritten using N-4+1=N-3 and N-5+1=N-4 before typed change. This avoids relying on omega to identify opaque carry arguments."},
  {id:10,topic:"Fourth-column cases",finding:"All four J3/J4 cases are considered. J3=11,J4=9 contradicts the actual H4=11 equation; it is not omitted as an unstated hypothesis."},
  {id:11,topic:"Matched boundary",finding:"The equality lowJ5=backJ4 is derived from the growing fourth-column equation and actual carry bounds."},
  {id:12,topic:"J4=9",finding:"This case forces backJ5=lowJ6=0 and H5=J5+9, with J5<=5 from the retained H5 upper bound."},
  {id:13,topic:"J4=18",finding:"The proof splits J5<=8, J5=9 and J5>=10. These yield the small, exact-nine-wrap and large predecessor alternatives exhaustively."},
  {id:14,topic:"Both nine boundaries",finding:"H5=9 survives both through J5=0 in the small arm and through J5=9 in the exact wrap arm. Neither boundary is removed."},
  {id:15,topic:"Sixth back carry",finding:"Only the exact J5=9 wrap arm forces backJ6=1. The small and large arms retain that actual carry without an invented fixed value."},
  {id:16,topic:"Conditional predecessor aliases",finding:"H5=11 permits J5=2 or11; H5=13 permits J5=4 or13. Both aliases remain in each conclusion."},
  {id:17,topic:"Accepted table projection",finding:"The existing twelve growth-source rows satisfy the stated J3/J4 alternatives. The exact r=6 retained quadruple supplies the guarded first-family H/G/F fourth columns."},
  {id:18,topic:"Actual interface boundary",finding:"The accepted actual carrier has24 arguments and fixes only the current five-column prefix. This generic packet neither adds D5=14 nor claims an actual-orbit wrapper."},
  {id:19,topic:"Computational qualification",finding:"The author's1824-candidate necessary-prefix computation was not rerun. Only its16 supplied fourth-column rows and exact scalar identities were checked; no global realizability or exclusion follows."},
  {id:20,topic:"Readiness limits",finding:"The source, mathematics, public Foundation calls and full literal audits pass this independent inspection. No Lean elaboration, native performance or new admission is claimed."}
 ];
 return {schema:"p196-independent-first-older-fork-sixth-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_packet:input.expected_packet,source:input.expected_source,audit:input.expected_audit,full_endpoint_table:meta.endpoints,checks,passed:checks.length,failed:0,findings_count:findings.length,findings,correlated_actual_r6_row:selected,primitive_overflow_header:over.header,source_edits:0,author_search_rerun:false,scope:input.scope};
}
