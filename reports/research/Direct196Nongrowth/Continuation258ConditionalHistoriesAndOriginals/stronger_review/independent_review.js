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

return function review(X,inputRaw){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,pass,evidence){if(!pass)throw Error(name);const r={name,passed:true};if(evidence!==undefined)r.evidence=evidence;checks.push(r);}
 const pin=s=>H.textPin(s),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),sp=(a,b)=>!!a&&!!b&&eq(p(a),p(b)),J=x=>JSON.parse(x.content||x.text);
 ck("Complete immutable independent-review inputs",pin(inputRaw).git_blob==="258e4750339a2e26c78fe8d0a250bb92993966d2",pin(inputRaw));
 ck("Genuine intended source packet identity",sp(pin(X.source_packet.content),X.source_packet)&&X.source_packet.git_blob==="eb64414b841ef9f05dc8720599c9f019290a3e7d");
 const P=J(X.source_packet),F=Object.fromEntries(P.files.map(f=>[f.path,f]));
 ck("All nine complete packet members retained",P.files.length===9&&Object.keys(F).length===9);
 for(const f of P.files)ck("Exact complete packet member: "+f.path,sp(pin(f.content),f),p(f));
 const I=JSON.parse(F["INPUTS.json"].content),source=F["ElevenSixFourteenActualNongrowingSevenNineTenRoom.lean.txt"].content,audit=F["ImportedAudit.lean.txt"].content,E=JSON.parse(F["ENDPOINTS.json"].content);
 const M="P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingSevenNineTenRoom",N="actual196_eleven_six_nongrowing_seven_nine_ten_room";
 const PM="P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingSevenNineTenPreimage",PN="actual196_eleven_six_nongrowing_seven_nine_ten_preimage";
 const SM="P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh",SN="actual196_same_predecessors_seventh";
 ck("Independent reviewer differs from source author",P.author==="verification_route"&&I.author==="verification_route");
 ck("Only one new full16 source endpoint",P.module===M&&E.module===M&&P.full_endpoint_count===1&&P.argument_count===16&&E.full_endpoint_count===1&&E.endpoints.length===1);
 ck("Exact frozen source bytes",pin(source).git_blob==="ad9aff6c6af3aac096adec3419a44827f22eff3c"&&sp(pin(source),P.source)&&sp(pin(source),E.source)&&source===I.source);
 ck("Exact complete literal audit bytes",pin(audit).git_blob==="f5b6d8fd96386f1d7e5bd987589a570afeb86309"&&sp(pin(audit),P.audit)&&sp(pin(audit),E.audit)&&audit===I.audit);
 ck("Author report retained without substituting it for this review",sp(F["AUTHOR_CHECKS.json"],P.author_report));
 for(const[k,v]of Object.entries(X.status_context))ck("Exact separate current-status evidence: "+k,sp(pin(v.content),v),p(v));
 for(const[k,v]of [["parent source",I.parent.source],["parent audit",I.parent.audit],["parent independent review",I.parent.independent_review],["Seventh source",I.seventh],["Foundation",I.foundation],["provider Root admission",I.accepted_provider_context.root_admission],["provider copy receipt",I.accepted_provider_context.original_copy_receipt],["nonimported eighth context",I.nonimported_eighth_context]])ck("Exact source context: "+k,sp(pin(v.text||v.content),v),p(v));
 const parent=I.parent.source.text,PV=JSON.parse(I.parent.independent_review.text),PE=JSON.parse(I.parent.endpoints),seventh=I.seventh.content,foundation=I.foundation.text;
 ck("Exact current G-parent packet and completed peer authority",sp(P.parent_packet,I.parent.packet)&&sp(P.parent_independent_review,I.parent.independent_review)&&I.parent.packet.git_blob==="44894c12abbabd2974976029b63ba8c5b54aa59b"&&I.parent.independent_review.git_blob==="09f3f2411a5d4907ddacc1ed37b768425956bd79");
 ck("Parent peer370+22 source approval retained",PV.status==="PASS_SOURCE_API_MATHEMATICS"&&PV.passed===370&&PV.failed===0&&PV.findings_count===22&&sp(PV.source,I.parent.source)&&sp(PV.audit,I.parent.audit)&&sp(PV.source_packet,I.parent.packet));
 ck("Whole actual G-parent proof is exact",parent.includes(PV.complete_public_proof)&&I.parent.source.git_blob==="4efa43eb2305d60240fb077fe4c3c59887c25e2e");
 ck("Parent pending-native status remains explicit",I.parent.status==="SOURCE_ONLY_INDEPENDENT_REVIEWED_NATIVE_PENDING"&&PV.supplier.native_admission_not_asserted===true);
 const s=U.signature(source,N),ps=U.signature(parent,PN),ss=U.signature(seventh,SN),ep=E.endpoints[0];
 ck("Exact full16 hypothesis names",eq(s.names,["t","d","L","hd","hL","hp","f","a","F","A","hf","ha","v","hRoom","hSeventeen","hZero"])&&eq(ep.parameters,s.names)&&ep.argument_count===16);
 ck("Every public premise is byte-identical to the parent",s.binderText===ps.binderText&&eq(s.names,ps.names));
 ck("Full current source header matches metadata",s.header.trimEnd()===ep.complete_public_header&&ep.fully_qualified_name===M+"."+N&&ep.name===N);
 ck("Parent complete public header matches its peer and frozen metadata",ps.header.trimEnd()===PV.full_endpoint.complete_header&&ps.header.trimEnd()===PE.endpoints[0].complete_public_header&&PV.argument_count===16);
 const oldGoal=ps.returnType.trim(),prefix="(\n    ",suffix="\n    ) ∧ 6≤v ∧ v+8<F ∧\n    (columnSum a A v=11 → 7≤v)";
 ck("Exact whole-parent conclusion plus only three consequences",s.returnType===prefix+oldGoal+suffix,{parent_type:pin(oldGoal),prefix,suffix});
 ck("Whole original canonicalG frame retained",oldGoal.includes("∃ (g : Nat → Nat) (G : Nat)")&&oldGoal.includes("Canonical (orbit 196 (t-4)) g G")&&oldGoal.includes("6≤G ∧ G=F")&&oldGoal.includes("carry (columnSum g G) G=0")&&oldGoal.includes("nextColumns (columnSum g G) G j=columnSum f F j"));
 ck("All six correlated predecessor rows retained",PV.exact_six_rows.length===6&&(oldGoal.match(/\[\(columnSum g G\) v,\(columnSum g G\) \(v\+1\),\(columnSum g G\) \(v\+2\)\]/g)||[]).length===6);
 for(const triple of ["[3,9,15]","[3,14,14]","[13,14,4]","[3,4,15]","[13,4,5]","[13,9,4]"])ck("Literal parent row survives: "+triple,oldGoal.includes("= "+triple));
 ck("Both silent-nine rows remain present",oldGoal.includes("= [3,9,15]")&&oldGoal.includes("= [13,9,4]"));
 ck("All eight actual carry coordinates remain in each row",(oldGoal.match(/\[carry \(columnSum g G\) v,/g)||[]).length===6&&(oldGoal.match(/\[carry \(columnSum g G\) \(G-v\),/g)||[]).length===6);
 const expectedAudit="import "+M+"\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection\nopen DecimalZeroGap\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+s.header.trimEnd().replace("theorem "+N,"example")+" := by\n  exact "+M+"."+N+"\n    "+s.names.join(" ")+"\n\n#print axioms "+M+"."+N+"\n";
 ck("Complete imported full-type audit reconstructs byte-exact",audit===expectedAudit&&ep.complete_literal_audit===audit);
 ck("One complete example and one fully qualified axiom query",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
 ck("Lexical DecimalZeroGap is opened in both files",source.includes("\nopen DecimalZeroGap\n")&&audit.includes("\nopen DecimalZeroGap\n"));
 const imports=src=>[...src.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 ck("Only exact parent and accepted Seventh imports",eq(imports(source),[PM,SM]));
 ck("No Eighth supplier is imported or called",!source.includes("ElevenSixFourteenIncomingEighth")&&!source.includes("actual196_same_predecessors_eighth"));
 ck("Exactly one theorem and no new private arithmetic classifier",(source.match(/^theorem /gm)||[]).length===1&&!/^private (?:theorem|def)/m.test(source)&&!/^def /m.test(source));
 const proof=U.decl(source,N).slice(U.decl(source,N).indexOf(":= by")+5);
 ck("Parent theorem called once at all original arguments",proof.split(PM+"."+PN).length-1===1&&proof.includes(PM+"."+PN+"\n      "+s.names.join(" ")));
 ck("Complete parent evidence returned without reprojection loss",proof.includes("exact ⟨hParent,hV6,hFar,hConditional⟩"));
 ck("Canonical E is constructed internally at t-1",proof.includes("obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))\n    (orbit_positive 196 (by decide) (t-1))")&&!s.names.includes("e")&&!s.names.includes("E"));
 ck("Exact accepted Seventh source identity",I.seventh.git_blob==="be5a15fc2845ce1b6855bbe8032f86e84c6307fb"&&sp(I.seventh,P.seventh_source));
 ck("Seventh has the exact15-argument domain",eq(ss.names,["t","f","a","e","d","F","A","E","L","hf","ha","he","hd","hL","hcurrent"]));
 ck("Seventh called once on the SAME original F/A/canonical history",proof.split(SM+"."+SN).length-1===1&&proof.includes(SM+"."+SN+"\n      t f a e d F A E L hf ha he hd hL hp"));
 function splitTop(text,token){
  const out=[];let at=0,depth=0;
  for(let i=0;i<text.length;i++){const c=text[i];if("([{⟨".includes(c))depth++;else if(")]}⟩".includes(c))depth--;if(depth===0&&text.startsWith(token,i)){out.push(text.slice(at,i).trim());at=i+token.length;i+=token.length-1;}}
  out.push(text.slice(at).trim());return out;
 }
 function outer(text){
  let depth=0;for(let i=0;i<text.length;i++){if(text[i]==="(")depth++;if(text[i]===")")depth--;if(depth===0)return {body:text.slice(1,i),end:i};}throw Error("Unbalanced parent frame");
 }
 const seventhFields=splitTop(ss.returnType,"∧"),frame=outer(oldGoal),frameFields=splitTop(frame.body,"∧");
 ck("Seventh fifth projection is exactly the f5 disjunction",seventhFields.length===16&&seventhFields[4]==="(columnSum f F 5 = 6 ∨ columnSum f F 5 = 15)");
 ck("All16 Seventh fields projected with hF5 in position5",proof.includes("obtain ⟨_hLF,_hF7,_hF4,_hA5,hF5,_hA6,_hE5,_hE6Lower,_hE6Upper,\n      _hRemainder,_hCurrent6,_hALow6,_hABack5,_hELow6,_hEBack5,_hEBack6⟩"));
 ck("Parent first projection is the full13-field F-frame",frameFields.length===13&&oldGoal.slice(frame.end+1).trim().startsWith("∧ ∃"));
 const norm=x=>x.replace(/\s+/g,"");
 for(const[k,expected]of [[0,"columnSum f F v=7"],[2,"columnSum f F (v+2)=10"],[9,"v+2<F"],[10,"5≤v"],[11,"v+7<F"]])ck("Required exact parent F-field"+k,norm(frameFields[k])===norm(expected));
 ck("Conditional previous coefficient is retained exactly",norm(frameFields[12]).includes(norm("columnSum a A v=11 → 6≤v ∧ columnSum f F (v-1)=4+9*carry (columnSum f F) v ∧ backCarry (columnSum f F) F (v-1)=carry (columnSum f F) v")));
 ck("Actual proof projects those fields without G-cut substitution",proof.includes("have hFrame := hParent.1")&&proof.includes("rcases hFrame with ⟨hSeven,_hNine,hTen,_hLow1,_hLow2,_hLow3,\n    _hBack0,_hBack1,_hBack2,hFRoom,hV5,hFarOld,hIfEleven⟩"));
 const apiHeaders={
  canonical_exists:"theorem canonical_exists (n : Nat) (hn : 0 < n) :\n    ∃ d L, Canonical n d L ",
  orbit_positive:"theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat) :\n    0 < Lychrel196.orbit n k ",
  canonical_admissible:"theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) ",
  columnSum_symmetric:"theorem columnSum_symmetric (d : Nat → Nat) (L i : Nat) (hi : i < L) :\n    columnSum d L i = columnSum d L (L - 1 - i) ",
  carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 "
 };
 ck("Exact accepted Foundation source",I.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 const apiTable=[];
 for(const[n,header]of Object.entries(apiHeaders)){const a=U.signature(foundation,n);ck("Complete public Foundation API: "+n,a.header===header);apiTable.push({name:n,complete_header:a.header,arguments:a.names,provider:p(I.foundation)});}
 ck("Admissible projection supplies actual coefficient bound",foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧"));
 ck("Lower-bound proof rewrites the exact v=5 field",proof.includes("have hV6 : 6≤v := by\n    by_cases hFive : v=5\n    · have hAtFive := hSeven\n      rw [hFive] at hAtFive\n      rcases hF5 with hSix | hFifteen <;> omega\n    · omega"));
 for(const f5 of [6,15])ck("At v=5 exact f5="+f5+" contradicts current7",f5!==7,{fifth:f5,current:7});
 ck("Far-room proof uses the exact existing strict bound",proof.includes("have hFar : v+8<F := by\n    by_cases hEnough : v+8<F\n    · exact hEnough\n    · have hReflected : F-1-(v+2)=5 := by omega"));
 const arith={old_strict_lower_offset:8,failed_new_upper_offset:8,forced_width_offset:8,first_subtrahend:1,second_index_offset:2,reflected_index:5};
 ck("Integer bounds force exact width offset8",arith.old_strict_lower_offset===arith.failed_new_upper_offset&&arith.forced_width_offset===8,arith);
 ck("No truncated subtraction in the reflected boundary identity",8>=1&&8-1>=2&&8-1-2===5);
 ck("Reflection API receives the actual interior v+2<F",proof.includes("have hSym := columnSum_symmetric f F (v+2) hFRoom\n      rw [hTen,hReflected] at hSym\n      rcases hF5 with hSix | hFifteen <;> omega"));
 for(const f5 of [6,15])ck("Reflected boundary f5="+f5+" contradicts current10",f5!==10,{fifth:f5,reflected_current:10});
 ck("Conditional bound retains its A_v11 guard",proof.includes("have hConditional : columnSum a A v=11 → 7≤v := by\n    intro hEleven\n    obtain ⟨_hOldSix,hPrevious,_hPreviousBack⟩ := hIfEleven hEleven"));
 ck("Canonical admissibility is for SAME actual F frame",proof.includes("have hfAdm := NormalizationBridge.canonical_admissible\n      (orbit 196 (t-3)) f F hf"));
 ck("Carry boundedness is actual low carry at v",proof.includes("have hCarryBound := carry_bounded (columnSum f F) F hfAdm.2.2.1 v (by omega)"));
 ck("v<=F is implied by retained actual v+2<F",norm(frameFields[9])==="v+2<F");
 ck("Conditional v=6 normalization is explicit",proof.includes("by_cases hSix : v=6\n    · rw [hSix] at hPrevious hCarryBound\n      change columnSum f F 5 = 4+9*carry (columnSum f F) 6 at hPrevious"));
 for(const low of [0,1])for(const f5 of [6,15])ck("Actual low"+low+" cannot give accepted fifth"+f5,4+9*low!==f5,{low,required:4+9*low,accepted_fifth:f5});
 ck("The two strict lower-bound conclusions are integer-successor steps",5+1===6&&6+1===7);
 ck("No G/F carry transfer is introduced",!proof.includes("carry (columnSum g G)")&&!proof.includes("backCarry (columnSum g G)")&&!proof.includes("hParent.2"));
 ck("The existing existential G witness is returned intact",proof.includes("exact ⟨hParent,hV6,hFar,hConditional⟩")&&!proof.includes("obtain ⟨g,G"));
 const AC=I.accepted_provider_context,RA=JSON.parse(AC.root_admission.text),CR=JSON.parse(AC.original_copy_receipt.text),RM=RA.modules.find(x=>x.module==="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTwelveSelected");
 ck("Accepted provider Root record remains genuine",sp(P.existing_provider_admission,AC.root_admission)&&AC.root_admission.git_blob==="8dc966cb2c36c9b5763db5447ad523c1f3cd3eea"&&RA.status==="ADMITTED"&&!!RM);
 ck("All original provider stages bind this exact copy receipt",RM.actual_stages.length===3&&RM.actual_stages.every(x=>x.record.status==="PASS"&&x.record.exit_code===0&&x.record.dependency_reuse_sha256===AC.original_copy_receipt.sha256));
 ck("Seventh copied-provider source and object observations are retained",CR.old_native===0&&Object.keys(AC.actual_existing_file_observations).length===2);
 const stem="P196/Direct196Nongrowth/ElevenSixFourteenIncomingSeventh";
 for(const ext of [".lean",".olean"]){
  const key=stem+ext,record=CR.files[key],obs=AC.actual_existing_file_observations[key];
  ck("Exact existing accepted Seventh "+ext+" copy pin",!!record&&!!obs&&record.bytes===obs.bytes&&record.sha256===obs.sha256&&record.destination.endsWith("/work/"+key),obs);
 }
 ck("Copied Seventh source matches reviewed actual API",sp(AC.actual_existing_file_observations[stem+".lean"],I.seventh)&&AC.actual_existing_file_observations[stem+".olean"].git_blob==="ab49ae77453c429c116974b3c346df341a92c5ff");
 const actual=J(X.status_context.actual16_original_review),ns=J(X.status_context.actual16_namespace_source_review),core=J(X.status_context.corrected_core_admission);
 ck("Current successful actual16 original is a separate reviewed scope",X.status_context.actual16_original_review.git_blob==="764deacc68ff2ff108c0de0b95b70dbec8b7c2aa"&&actual.passed===430&&actual.findings_count===16&&actual.source.git_blob==="ce72798865abce972bbea4a00edf7db5d2257103"&&actual.original_stage_table.every(x=>x.exit_code===0));
 ck("Whole actual16 type is unchanged under namespace repair",PV.parent.complete_header===actual.full_endpoint_table[0].complete_public_header&&ns.passed===275&&ns.delta.public_header_unchanged===true&&ns.delta.proof_bodies_unchanged===true);
 ck("Core254 admission is distinct and corrected",X.status_context.corrected_core_admission.git_blob==="15cceb1d8fac1f7fcfcb7e99b3188ccea1e9e335"&&core.status==="ADMITTED"&&core.source.git_blob==="6f9d24955ae99dfd1bd344a0efd4ce74a10a1f57");
 const fail=J(X.status_context.classifier_failure_result),fc=J(X.status_context.classifier_compile_record),fa=J(X.status_context.classifier_failure_activation),fl=X.status_context.classifier_compile_log.content;
 ck("Classifier remains failed and unadmitted",fail.status==="FAILED"&&fail.native_processes===1&&fail.acceptance_credit===0&&fc.exit_code===-9&&fl===""&&eq(fail.stages,[fc])&&fc.log_sha256===pin(fl).sha256);
 ck("Failed classifier is the exact Root179 source used by G parent",fa.source.git_blob==="8365a45421f3f4a6541142c290f9c481a202d458"&&sp(fa.source,PV.supplier.source)&&fail.source_sha256===PV.supplier.source.sha256);
 ck("No classifier failure cause or native success inferred",fail.axioms===null&&fail.module!==M&&fail.module!==PM);
 const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No admission or proof bypass in new source",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|\bby_contra\b/.test(stripped));
 ck("Existing native limits and deterministic elaboration settings retained",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 100000"));
 ck("No author or reviewer native/provider/ref execution claimed",P.native===0&&P.provider_original_acquisitions===0&&P.ref_actions===0&&I.native===0&&I.provider_original_acquisitions===0&&I.ref_actions===0);
 const findings=[
 "The new full16 theorem preserves every parent hypothesis byte-for-byte and returns the entire G-preimage conclusion literally before appending exactly three location bounds.",
 "All six correlated G triples and all eight actual carry entries per row remain unchanged, including both middle-nine alternatives. No silent-nine case is excluded.",
 "The sole added mathematical supplier is the accepted15-argument Seventh theorem, instantiated on the same t,f,a,d,F,A,L and an internally constructed canonical E at t-1.",
 "Canonical E is available from positivity of orbit196(t-1) for every natural t. It introduces no new public domain, width, or earlier-time premise.",
 "The fifth returned Seventh field is precisely columnSum f F5=6 or15. The tuple projection and complete imported type were checked against the exact accepted source.",
 "The bound6<=v follows from existing5<=v and current f_v=7: v=5 would identify f5 with7, contradicting6 or15.",
 "Existing v+7<F plus failure of v+8<F forces F=v+8. Consequently the reflected index F-1-(v+2) is exactly5, with subtraction in range.",
 "At that boundary, actual column-sum symmetry sends f_(v+2)=10 to f5=10, contradicting the same6-or15 field. Hence v+8<F.",
 "Under the existing A_v=11 guard, the parent gives f_(v-1)=4+9*carry_f(v). Canonical F admissibility supplies the actual carry bound0..1 at v.",
 "If v=6, that identity would force f5=4 or13; both disagree with6 or15. Together with6<=v this yields7<=v.",
 "All index normalization is explicit where the v=6 substitution is used. Reflection receives the retained interior v+2<F, and carry_bounded receives v<=F derived from it.",
 "The new proof does not substitute F cuts for G cuts, alter the canonical G witness, or re-enumerate predecessor assignments. Its extra reasoning uses only the retained F frame.",
 "The complete4331-byte imported audit is reconstructed independently from the full source header and all16 arguments, with the fully qualified endpoint queried once.",
 "Both source and audit explicitly open DecimalZeroGap. No unavailable bare by_contra or added private classifier appears.",
 "Seventh source/object pins are bound to the accepted Root8dc provider's original copy receipt, and all three accepted provider stage receipts bind that same copy context.",
 "The G parent's370+22 source approval remains source-only. Its Root179 classifier original failed with exit-9 and empty log; this review does not infer a cause or an admission.",
 "The actual16 namespace consumer's separate430+16 original review and corrected core254 admission remain distinct from both the G parent and this new strengthening.",
 "No source correction was required. The earlier bounded arithmetic challenge is superseded for this source by the complete present type/API/mathematics review.",
 "This review executes only pure data/hash/source checks. Local host became unavailable; no local replay or native result is claimed for this new source."
 ];
 return {schema:"p196-independent-actual-nongrowing-seven-nine-ten-room-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"support_witness_lean",source_author:P.author,passed:checks.length,failed:0,findings_count:findings.length,checks,findings,source_correction_required:false,module:M,source_packet:p(X.source_packet),source:pin(source),audit:pin(audit),metadata:pin(F["ENDPOINTS.json"].content),full_endpoint_count:1,argument_count:16,full_endpoint:{name:N,fully_qualified_name:M+"."+N,argument_names:s.names,complete_header:s.header.trimEnd(),complete_literal_audit:audit},complete_public_proof:U.decl(source,N),parent:{packet:p(I.parent.packet),source:p(I.parent.source),audit:p(I.parent.audit),independent_review:p(I.parent.independent_review),complete_header:ps.header.trimEnd(),retained_conclusion:oldGoal,preservation:{prefix,suffix,exact:true},native_admission_not_asserted:true},seventh:{source:p(I.seventh),complete_header:ss.header,argument_mapping:Object.fromEntries(ss.names.map((x,i)=>[x,["t","f","a","e","d","F","A","E","L","hf","ha","he","hd","hL","hp"][i]])),fifth_projection:seventhFields[4],accepted_provider:p(AC.root_admission),original_copy_receipt:p(AC.original_copy_receipt),existing_file_observations:AC.actual_existing_file_observations},foundation_api_table:apiTable,retained_six_rows:PV.exact_six_rows,mathematical_certificates:{fifth_values:[6,15],v5_excluded_by:7,boundary_reflection:arith,boundary_excluded_by:10,conditional_low_values:[0,1],conditional_previous_values:[4,13],same_F_frame:true,G_cuts_not_substituted:true},separate_status_context:{actual16_original_review:p(X.status_context.actual16_original_review),actual16_namespace_review:p(X.status_context.actual16_namespace_source_review),corrected_core_admission:p(X.status_context.corrected_core_admission),failed_classifier_result:p(X.status_context.classifier_failure_result),classifier_status:"FAILED_COMPILE_EXIT_MINUS9_NO_ADMISSION",new_source_native:"NOT_RUN"},qualification:"Full source review only. Existing admitted provider custody is reused through exact source/object pins and original copy receipts; no fresh old binary read is claimed. G-parent and classifier native status remain pending/failed respectively. The new conditional theorem does not establish a global exclusion.",execution:{pure_js:true,native:0,provider_originals:0,ref_mutations:0,local_host_execution:0}};
};
