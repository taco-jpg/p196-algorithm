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



return function reviewNGCenter(R) {
 const checks=[];function ok(name,passed,evidence){checks.push({name,passed:!!passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error("Independent check failed: "+name);}
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),compact=s=>s.replace(/\s+/g,"");
 const pinMatch=(s,p)=>["bytes","sha256","git_blob"].every(k=>H.textPin(s)[k]===p[k]);
 const packet=JSON.parse(R.packet_raw),files=R.files,I=JSON.parse(files["AUTHOR_INPUTS.json"]);
 ok("Exact current Root packet",pinMatch(R.packet_raw,R.packet_pin));
 ok("Complete twelve-file packet intake",packet.files.length===12&&Object.keys(files).length===12);
 for(const d of packet.files)ok("Exact full member "+d.path,pinMatch(files[d.path],d),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const source=files["ActualElevenOlderThirdWidthFourteenCenter.lean.txt"],audit=files["ImportedAudit.lean.txt"];
 ok("Public source and audit use the declared exact bodies",source===I.source&&audit===I.audit&&pinMatch(source,packet.source)&&pinMatch(audit,packet.audit));
 for(const[k,text]of Object.entries(I.contexts))ok("Exact complete context "+k,pinMatch(text,I.pins[k]),I.pins[k]);
 const src=U.signature(source,packet.endpoint),aud=U.signature(audit,"audit","example"),
  par=U.signature(I.contexts.parent_source,"actual196_older_third_four_nongrowing_history"),
  pa=U.signature(I.contexts.parent_audit,"parent_audit","example");
 function firstConj(s){
  if(s[0]!=="(")throw Error("Expected explicit retained first conjunct");
  let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")"&&--depth===0){end=i;break;}}
  if(end<0)throw Error("Missing close");
  const tail=s.slice(end+1).trim();if(!tail.startsWith("∧"))throw Error("Missing conjunction");
  return{first:s.slice(1,end),tail:tail.slice(1).trim()};
 }
 const a=firstConj(src.returnType),b=firstConj(aud.returnType),p=firstConj(par.returnType),pA=firstConj(pa.returnType);
 ok("Original twenty-four arguments remain in the same order",src.names.length===24&&eq(src.names,par.names));
 ok("Every original typed binder is unchanged apart from layout",eq(src.groups.map(compact),par.groups.map(compact)));
 ok("Complete imported audit checks the same twenty-four typed binders",eq(src.groups.map(compact),aud.groups.map(compact)));
 ok("Entire NG parent statement is retained literally",a.first===par.returnType);
 ok("Entire definition-expanded parent audit is retained literally",b.first===pa.returnType);
 const needle="N = T+1 ∧ L = T+5",suffix=" ∧\n                  (L = 18 → columnSum m N 6 ≠ 3 ∧ columnSum m N 6 ≠ 12)";
 ok("Parent SAME-X final width record is unique",U.count(p.tail,needle)===1&&U.count(pA.tail,needle)===1);
 ok("Only the same existing X record is strengthened",a.tail===p.tail.replace(needle,needle+suffix));
 ok("Expanded audit has the identical one-record extension",b.tail===pA.tail.replace(needle,needle+suffix));
 ok("Exact source inverse removes only the new implication",a.tail.replace(needle+suffix,needle)===p.tail);
 ok("Exact audit inverse removes only the new implication",b.tail.replace(needle+suffix,needle)===pA.tail);
 ok("L18 remains conclusion-side and is not a new caller premise",!src.binderText.includes("18")&&U.count(src.returnType,"L = 18 →")===1);
 ok("Inherited M1=11 guard is retained before the SAME X witness",a.tail.includes("(columnSum m N 1 = 11 →\n                ∃ (x : Nat → Nat) (T : Nat),"));
 ok("The complete unchanged X clocks and candidate exclusions remain",["hSix","hFive","hPairs","hXGrow","hQT","hClocks","hNT","hLT"].every(n=>I.build_inputs.proof.includes(n)));
 ok("All public source/audit types are balanced",[src.source_type,aud.source_type,par.source_type,pa.source_type].every(U.balanced));
 ok("One literal parent import",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory"]));
 ok("Only one new public endpoint",eq([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[packet.endpoint]));
 ok("Exactly the three stated private lemmas",eq([...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["nongrowing_center_profiles","even_fourteen_emission","nongrowing_fourteen_center"]));
 ok("Both F5 alternatives remain in the full parent",src.returnType.includes("columnSum f U 5 = 6")&&src.returnType.includes("columnSum f U 5 = 15"));
 ok("No M-back6 assignment is introduced",!/\bbackCarry\s+\(columnSum m N\)\s+N\s+6\s*=\s*[01]/.test(src.returnType));
 ok("No uniform group2 exclusion or growing-family source is used",!source.includes("UniformGroup")&&!source.includes("GrowingCenterObstruction")&&!source.includes("OuterBranch"));
 ok("No proof admission or unsafe native tactic",!/^\s*(?:axiom|opaque)\b/m.test(source)&&!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source));
 ok("No unavailable by_contra tactic",!/\bby_contra\b/.test(source));
 ok("Source resource options unchanged",source.includes("set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
 const helper=U.decl(source,"nongrowing_fourteen_center"),emission=U.decl(source,"even_fourteen_emission"),prof=U.decl(source,"nongrowing_center_profiles");
 const body=source.slice(src.end+6,source.indexOf("\n#print",src.end));
 ok("No new predecessor or reselected witness is constructed",!/\bcanonical_exists\b/.test(body));
 ok("The actual parent is called once with the original twenty-four arguments",U.count(body,"ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history")===1&&body.includes(par.names.join(" ")));
 ok("Whole parent and same J/K/M/S/V/W are returned",body.includes("refine ⟨hCurrent, ?_⟩")&&body.includes("w, Q, hWRecord, ?_⟩"));
 ok("Every SAME-X record field is retained before the new conditional",body.includes("refine ⟨x, T, hx, hT12, hXW, hPred, hSix, hFive,\n    hPairs, hXGrow, hQT, hClocks, hNT, hLT, ?_⟩"));
 ok("Width N14 comes from the retained L=N+4 field",body.includes("have hLN := hM.2.2.1")&&body.includes("have hN14 : N = 14 := by omega"));
 const sourceFields=[
  ["S width fork","rcases hSRecord.2.2 with hG | hNG"],
  ["S width equality","have hPN := hNG.2.2"],
  ["V width fork","rcases hVRecord.2.2.2.2.2.2 with hG | hNG"],
  ["V width equality","have hNR := hNG.2.2.2"],
  ["W width equality","have hQR := hWRecord.2.1"],
  ["W canonical","(orbit 196 (t-11)) w Q hWRecord.1"],
  ["V canonical","(orbit 196 (t-10)) v R hVRecord.1"],
  ["S canonical","(orbit 196 (t-9)) s P hSRecord.1.1"],
  ["S same-prefix normalization","rw [hP14] at hSRecord hVRecord hWRecord hSZero hsAdm"],
  ["V same-prefix normalization","rw [hR14] at hVRecord hWRecord hVZero hvAdm"],
  ["W same-prefix normalization","rw [hQ14] at hWRecord hwAdm"]
 ];
 for(const[label,text]of sourceFields)ok(label+" exact proof projection",body.includes(text));
 ok("Wrong M1=2 branches are separated from M1=11",U.count(body,"have hM2 := hG.1")===4&&body.includes("intro hM11"));
 const localSig=U.signature(source,"nongrowing_fourteen_center");
 ok("Local center lemma has the exact fifteen explicit arguments",localSig.names.length===15,{names:localSig.names,header:localSig.header});
 ok("Local center lemma does not need Admissible m or a free carry",!localSig.binderText.includes("Admissible 14 m")&&localSig.returnType==="m 6 ≠ 3 ∧ m 6 ≠ 12");
 ok("Exact normalized fifteen-argument local invocation",
  body.includes("(columnSum w 14) (columnSum v 14) (columnSum s 14) (columnSum m N)\n    hwAdm hvAdm hsAdm hWRecord.2.2.2.1 hVZero hSZero\n    hWRecord.2.2.1 hVRecord.2.2.2.1\n    (fun i hi => hSRecord.1.2.2.1 i (by omega))\n    hWRecord.2.2.2.2 hM11"));
 const F=I.contexts.foundation;
 const folded=U.signature(F,"folded_emission_no_overflow"),bounded=U.signature(F,"carry_bounded"),admissible=U.decl(F,"Admissible");
 ok("Foundation folded emission has the exact six arguments",folded.names.length===6,{header:folded.header});
 ok("Foundation reflected carry index is width-minus-one-minus-column",
  compact(folded.returnType)==="nextColumnsqLi=(qi+carryqi)%10+(qi+carryq(L-1-i))%10");
 ok("Foundation carry bound is binary inside the admissible width",bounded.names.length===3&&compact(bounded.returnType)==="∀i,i≤L→carryqi≤1");
 ok("Foundation symmetry field is the same one used in the proof",admissible.includes("(∀ i, i < L → q i = q (L - 1 - i))"));
 ok("Width14 column6 reflected index is7",14-1-6===7);
 ok("Width14 column5 reflected carry index is8",14-1-5===8);
 ok("Center emission directly substitutes the actual carry recurrence",emission.includes("change nextColumns q 14 6 =")&&emission.includes("have hc : carry q 7 = (q 6 + carry q 6) / 10 := rfl")&&emission.includes("rw [hc] at he"));
 const wDef=U.decl(I.contexts.w_source,"fiveQuadruples");
 const words=[...wDef.matchAll(/\[(?:\d+,){5}\d+\]/g)].map(x=>JSON.parse(x[0]));
 ok("The exact W table contains five correlated quadruples",words.length===20);
 const quads=Array.from({length:5},(_,i)=>words.slice(4*i,4*i+4));
 const ng=quads.filter(q=>q[0][1]===11),grow=quads.filter(q=>q[0][1]===2);
 ok("All four NG groups are retained and growing group is guarded out",ng.length===4&&grow.length===1);
 function carry(w,n){let c=0;for(let i=0;i<n;i++)c=Math.floor((w[i]+c)/10);return c;}
 function emit(a,low,back){return(a+low)%10+(a+back)%10;}
 function center(a,c){const next=Math.floor((a+c)/10);return emit(a,c,next);}
 const profiles=[];
 for(const[n,q]of ng.entries()){
  const[M,S,V,W]=q,cs=carry(S,6);
  const z={M,S,V,W,Wlow5:carry(W,5),Wlow6:carry(W,6),Vlow5:carry(V,5),Vlow6:carry(V,6),Slow6:cs};
  ok("NG group "+n+" exact low-carry profile",z.Wlow5===0&&z.Wlow6===1&&z.Vlow5===1&&z.Vlow6===0,z);
  ok("NG group "+n+" exact V5/S5 relation",V[5]<=8&&S[5]===2*V[5]+1);
  ok("NG group "+n+" conditional W5/V5 relation",cs!==0||V[5]+19===2*W[5]);
  const vbacks=[0,1].filter(c=>emit(V[5],1,c)===S[5]);
  ok("NG group "+n+" forces the actual V reflected carry8 to zero",eq(vbacks,[0]),{v5:V[5],s5:S[5],allowed:vbacks});
  if(cs===0){
   const wbacks=[0,1].filter(c=>emit(W[5],0,c)===V[5]);
   ok("NG group "+n+" zero-S case forces W reflected carry8 to one",eq(wbacks,[1]),{w5:W[5],v5:V[5],allowed:wbacks});
  }
  profiles.push(z);
 }
 const symbolicV=[];
 for(let v5=0;v5<=8;v5++)for(let b8=0;b8<=1;b8++){
  if(emit(v5,1,b8)!==2*v5+1)continue;
  ok("V5 analytic carry restriction at "+v5,b8===0);symbolicV.push({v5,b8});
 }
 ok("V reflected carry lemma covers its entire nine-value coefficient domain",symbolicV.length===9);
 const symbolicW=[];
 for(let w5=0;w5<=18;w5++)for(let v5=0;v5<=8;v5++)for(let b8=0;b8<=1;b8++){
  if(Math.floor(w5/10)!==1||v5+19!==2*w5||emit(w5,0,b8)!==v5)continue;
  ok("W5 analytic carry restriction at "+w5,b8===1);symbolicW.push({w5,v5,b8});
 }
 ok("W reflected carry restriction uses only its exact analytic domain",symbolicW.length===4);
 const vCenters=[],wCenters=[],outcomes=[];
 for(let v6=0;v6<=18;v6++){
  const c7=Math.floor(v6/10),c8=Math.floor((v6+c7)/10);
  if(c8===0){
   ok("V-center bound at "+v6,v6<=9);
   const s6=center(v6,0);
   ok("V-center exact doubling at "+v6,s6===2*v6);
   vCenters.push({v6,c7,c8,s6});
  }
 }
 ok("Complete V center domain contains exactly zero through nine",eq(vCenters.map(x=>x.v6),[0,1,2,3,4,5,6,7,8,9]));
 for(let w6=0;w6<=18;w6++){
  const c7=Math.floor((w6+1)/10),c8=Math.floor((w6+c7)/10);
  if(c8===1){
   ok("W-center actual middle carry at "+w6,c7===1);
   const v6=center(w6,1);
   ok("W-center even successor at "+w6,v6===2*((w6+1)%10));
   wCenters.push({w6,c7,c8,v6});
  }
 }
 ok("Complete W center domain contains exactly nine through eighteen",eq(wCenters.map(x=>x.w6),[9,10,11,12,13,14,15,16,17,18]));
 for(let v6=0;v6<=9;v6++){
  const s6=2*v6,m6=center(s6,1);
  ok("S-low-one terminal exclusion at "+s6,m6!==3&&m6!==12);
  outcomes.push({case:"S_low6=1",v6,s6,m6});
 }
 for(let v6=0;v6<=9;v6+=2){
  const s6=2*v6,m6=center(s6,0);
  ok("S-low-zero terminal exclusion at "+s6,m6!==3&&m6!==12);
  outcomes.push({case:"S_low6=0",v6,s6,m6});
 }
 ok("Exact ten one-carry center outputs",eq(outcomes.filter(x=>x.case==="S_low6=1").map(x=>x.m6),[1,5,9,13,17,2,6,10,14,18]));
 ok("Exact five zero-carry center outputs",eq(outcomes.filter(x=>x.case==="S_low6=0").map(x=>x.m6),[0,8,16,5,13]));
 ok("The local fact does not claim an outright contradiction",outcomes.some(x=>x.m6===6)&&outcomes.some(x=>x.m6===13));
 const proofAnchors=[
  "have hV8 : carry v 8 = 0 := by omega",
  "change v 6 = v 7 at hV67",
  "have hVStep7 : carry v 7 = (v 6 + carry v 6) / 10 := rfl",
  "have hVStep8 : carry v 8 = (v 7 + carry v 7) / 10 := rfl",
  "have hVSmall : v 6 ≤ 9 := by omega",
  "have hSDouble : s 6 = 2 * v 6 := by omega",
  "by_cases hS6Zero : carry s 6 = 0",
  "have hW8 : carry w 8 = 1 := by omega",
  "change w 6 = w 7 at hW67",
  "have hW7 : carry w 7 = 1 := by omega",
  "have hVEven : v 6 = 2 * ((w 6 + 1) % 10) := by omega",
  "have hS6One : carry s 6 = 1 := by omega"
 ];
 for(const s of proofAnchors)ok("Exact analytic proof step "+s,helper.includes(s));
 ok("Both final cases prove both target exclusions",U.count(helper,"intro hBad")===4&&U.count(helper,"constructor")===2);
 const meta=JSON.parse(files["ENDPOINTS.json"]);
 ok("Endpoint metadata binds current source and audit",eq(meta.source,packet.source)&&eq(meta.audit,packet.audit));
 ok("Endpoint metadata exposes full24",meta.full===1&&meta.arguments===24&&meta.module===packet.module&&meta.endpoint===packet.endpoint);
 ok("Audit has exactly one complete literal example",U.count(audit,"\nexample")===1);
 ok("Audit names the precise public theorem",audit.includes("#check @"+packet.module+"."+packet.endpoint)&&audit.includes("#print axioms "+packet.module+"."+packet.endpoint));
 ok("Audit expands inherited finite tables",!/\b(?:fiveQuadruples|fiveTriples|sixPairs|remainingPairs|forkSources|sixCutRoots|fiveCutRoots)\b/.test(aud.returnType));
 const parentPeer=JSON.parse(R.parent_peer_raw),wPeer=JSON.parse(R.w_peer_raw);
 ok("Bound original NG independent875+17 report",H.textPin(R.parent_peer_raw).git_blob==="664a43e1a66b535c231cec1616c0c30c463ef184"&&parentPeer.passed===875&&parentPeer.findings_count===17);
 ok("NG independent source binding matches this exact parent",JSON.stringify(parentPeer.source).includes(I.pins.parent_source.git_blob)&&JSON.stringify(parentPeer.source).includes(I.pins.parent_source.sha256));
 ok("Bound original W independent1048+19 report",H.textPin(R.w_peer_raw).git_blob==="74199c546cb46c3687af8b695b0c0b6c42dd054f"&&wPeer.passed===1048&&wPeer.findings_count===19);
 const authorRun=new Function(files["AUTHOR_CHECKER.js"])()(I);
 ok("Author85+12 DATA report independently replayed whole",JSON.stringify(authorRun,null,2)+"\n"===files["AUTHOR_REPORT.json"]&&authorRun.passed===85&&authorRun.findings.length===12);
 const P=new Function(I.parser+";return {compact,declaration,firstConj};")();
 const built=new Function(I.builder+";return buildNGFourteen;")()(P,I.build_inputs);
 ok("Published builder reproduces whole source and whole audit",built.source===source&&built.audit===audit);
 ok("Author’s source-only width-record correction remains explicit",I.history.length===1&&I.history[0].native_failure===false&&I.history[0].new_source.git_blob===packet.source.git_blob);
 const findings=[
  "The public endpoint has the original24 typed premises. L18 and M1=11 remain conclusion-side guards, not new domain assumptions.",
  "The whole NG parent and its complete expanded audit are literal first conjuncts. A single implication is appended to the existing SAME X record.",
  "SAME J/K/M/S/V/W/X witnesses, actual clock vector, earlier finite exclusions, both F5 alternatives and free M-back6 are retained.",
  "N14 is derived from current L18 and retained L=N+4. The NG branches give P=N, N=R and Q=R, hence S/V/W width14.",
  "The four wrong M1=2 branches contradict the existing M1=11 guard. No family is dropped merely from a computational selection.",
  "The canonical admissibility instances use the existing W at t-11, V at t-10 and S at t-9 with their actual widths.",
  "Every P/R/Q rewrite includes the correlated W record where necessary. The exact same S/V/W columns therefore reach the local center lemma.",
  "The actual local call has fifteen explicit arguments and retains M as columnSum m N. Its S-to-M room is obtained from N14, with no new premise.",
  "The fiveQuadruples table has exactly four NG cases; their low-carry values and coefficient relations were recomputed independently from the literal table.",
  "At column5, V5<=8 means neither addend wraps unexpectedly. The exact S5=2V5+1 equation forces V carry8=0.",
  "Width14 reflects index6 to7. The V carry7/8 recurrences therefore give V6<=9 and S6=2V6.",
  "When S carry6=0, the retained relation V5+19=2W5 and exact W column5 emission force W carry8=1.",
  "W carry6=1, carry8=1 and symmetry force carry7=1. Consequently V6 is even and S6 is divisible by4.",
  "When S carry6=1, its ten possible even center values emit [1,5,9,13,17,2,6,10,14,18]. Neither3 nor12 occurs.",
  "When S carry6=0, its five divisible-by-four center values emit [0,8,16,5,13]. Neither3 nor12 occurs.",
  "These finite arithmetic checks cover bounded local equations, not complete orbit words or a width-specific realization census.",
  "Foundation folded_emission_no_overflow and carry_bounded are checked against their exact accepted source headers. Fixed numeral reflected indices reduce definitionally.",
  "The source contains no new scalar classifier, future-room hypothesis, unchecked admission, unsafe tactic or native execution.",
  "The original static P=14 record correction is retained; it was not an observed native failure. No further source correction was required.",
  "The current result alone does not exclude L18 or prove width19. A distinct forward necessity would be needed to close the NG branch.",
  "Prior NG875+17 and W1048+19 reviews are reused with exact raw bindings and not recounted as fresh checks. Current native/host/provider/ref remain zero."
 ];
 return {schema:"p196-independent-ng-width14-center-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
  passed:checks.length,failed:0,findings_count:findings.length,packet:R.packet_pin,source:packet.source,audit:packet.audit,
  full_endpoint:{module:packet.module,name:packet.endpoint,arguments:src.names,complete_public_header:src.header,complete_expanded_audit:aud.header},
  prior_reviews:{NG:{pin:H.textPin(R.parent_peer_raw),checks:875,findings:17,reexecuted:false},W:{pin:H.textPin(R.w_peer_raw),checks:1048,findings:19,reexecuted:false}},
  arithmetic:{profiles,symbolic_V_carry8:symbolicV,symbolic_W_carry8:symbolicW,V_centers:vCenters,W_centers:wCenters,complete_center_outcomes:outcomes},
  analytic_api_headers:{folded:folded.header,bounded:bounded.header,private_center:localSig.header},
  checks,findings,author_reproduction:{checks:85,findings:12,whole_report_exact:true,whole_source_audit_exact:true},
  qualification:{source_only:true,independent_native:false,host:0,provider_original:0,ref_changes:0,admission:false,width19_claim:false}};
};
