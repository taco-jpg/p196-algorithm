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



 function independentInverse(p){
  let states=[{word:[],low:0,back:0}];
  for(const value of p){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)
    if(Math.floor((a+z)/10)===s.back&&value===(a+s.low)%10+(a+z)%10)
     next.push({word:[...s.word,a],low:Math.floor((a+s.low)/10),back:z});
   states=next;
  }
  const non=states.map(s=>s.word).filter(w=>(w[0]??0)>0);
  if(!p.length||p[0]<=0||p[0]>10)return non;
  const a0=p[0]<=9?p[0]+9:9;
  states=[{word:[a0],previous:a0,low:Math.floor(a0/10),back:1}];
  for(const value of p.slice(1)){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)
    if(Math.floor((s.previous+z)/10)===s.back&&value===(a+s.low)%10+(s.previous+z)%10)
     next.push({word:[...s.word,a],previous:a,low:Math.floor((a+s.low)/10),back:z});
   states=next;
  }
  return non.concat(states.filter(s=>[0,1].some(z=>Math.floor((s.previous+z)/10)===s.back)).map(s=>s.word));
 }

function checkCenterFinite(I,B,add) {
  const key=w=>w.join(","),port=new Function(I.inverse_program)();
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sorted=a=>a.map(key).sort();
  const map=new Map(I.rank_nodes.map(r=>[key(r.word),r]));
  add("Exactly 88 distinct complete rank nodes",I.rank_nodes.length===88&&map.size===88);
  add("Exactly 32 distinct cut roots",I.cut_roots.length===32&&new Set(I.cut_roots.map(key)).size===32);
  let edges=0;
  for(let i=0;i<I.rank_nodes.length;i++){
    const r=I.rank_nodes[i],p=port.prefixPredecessors(r.word),q=independentInverse(r.word);
    add("Rank node "+i+" has six bounded coefficients",r.word.length===6&&r.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&r.word[0]>0,{word:r.word,rank:r.rank});
    add("Rank node "+i+" has complete literal predecessors",eq(p,r.predecessors));
    add("Rank node "+i+" agrees with independent iterative inverse",eq(sorted(q),sorted(p)));
    add("Rank node "+i+" has strict complete rank closure",r.predecessors.every(w=>map.has(key(w))&&map.get(key(w)).rank<r.rank));
    add("Rank node "+i+" has exact finite rank",r.rank===(r.predecessors.length?1+Math.max(...r.predecessors.map(w=>map.get(key(w)).rank)):0));
    add("Rank node "+i+" forbids the width-six symmetric boundary",r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]);
    edges+=p.length;
  }
  add("The complete certificate has 58 edges and maximum rank three",edges===58&&Math.max(...I.rank_nodes.map(r=>r.rank))===3);
  for(let i=0;i<I.cut_roots.length;i++)add("Cut root "+i+" is covered at rank at most three",map.has(key(I.cut_roots[i]))&&map.get(key(I.cut_roots[i])).rank<=3);
  const cuts=new Set(I.cut_roots.map(key)),expected=[],raw=[];
  add("Parent has twenty exact correlated triples",I.twenty_triples.length===20&&new Set(I.twenty_triples.map(JSON.stringify)).size===20);
  const oldDecl=U.decl(I.parent_source,"twentyTriples");
  const oldList="["+I.twenty_triples.map(p=>"("+p.map(JSON.stringify).join(",")+")").join(",")+"]";
  add("Parent triple data matches its actual public definition",oldDecl.includes(":= "+oldList+"\n"));
  for(let i=0;i<I.twenty_triples.length;i++){
    const p=I.twenty_triples[i],incoming=port.prefixPredecessors(p[2]);
    add("Triple "+i+" uses a complete independent q18 inverse",eq(sorted(incoming),sorted(independentInverse(p[2]))));
    for(const w of incoming){
      raw.push([...p,w]);
      if(!cuts.has(key(w)))expected.push([...p,w]);
    }
  }
  const canon=a=>a.map(JSON.stringify).sort();
  add("Complete q18 intake has 54 cases",raw.length===54);
  add("Exactly 32 incoming cases are removed by the complete rank certificate",raw.filter(p=>cuts.has(key(p[3]))).length===32);
  add("The 22 quadruples are the entire uncut correlated remainder",expected.length===22&&eq(canon(expected),canon(I.quadruples)));
  add("No quadruple is duplicated",new Set(I.quadruples.map(JSON.stringify)).size===22);
  let ng=0,gg=0;
  const parity=[];
  for(let i=0;i<I.quadruples.length;i++){
    const p=I.quadruples[i],[u,q16,q17,q18]=p,ngCase=q16[0]===5&&q17[0]===2&&q18[0]===1,
      ggCase=q16[0]===9&&q17[0]===18&&q18[0]===9;
    add("Quadruple "+i+" retains the actual U outer ten",u[0]===10);
    add("Quadruple "+i+" has exactly the stated clock alternative",ngCase!==ggCase);
    const incoming=port.prefixPredecessors(q17);
    add("Quadruple "+i+" q18 is an actual inverse-table member",incoming.some(w=>eq(w,q18)));
    add("Quadruple "+i+" is outside every finite cut root",!cuts.has(key(q18)));
    if(ngCase){
      ng++;
      const odd=p.map((w,j)=>w[5]%2===1?j:-1).filter(j=>j>=0);
      add("NG quadruple "+i+" contradicts at least one width-eleven center",odd.length>0,{center_index:5,widths:[11,11,11,11],odd_positions:odd});
      parity.push({quadruple:p,clock:"NG",widths:[11,11,11,11],odd_positions:odd});
    }else{
      gg++;
      add("GG quadruple "+i+" contradicts the q18 width-nine center",q18[4]%2===1,{center_index:4,q18_width:9,value:q18[4]});
      parity.push({quadruple:p,clock:"GG",widths:[11,10,9,9],odd_positions:[3]});
    }
  }
  add("All twelve NG and ten GG alternatives are retained",ng===12&&gg===10,{NG:ng,GG:gg});
  add("The NG center is exactly the reflected center",11-1-5===5);
  add("The GG q18 center is exactly the reflected center",9-1-4===4);
  add("The q18 clock is not inferred from outer nine alone",I.actual.proof.includes("numeric_outer_eighteen_predecessor")&&I.actual.proof.includes("h18At.2.2.2.1"));
  const sourceRoots=JSON.stringify(I.cut_roots);
  add("Generic source emits all exact roots",B.genericSource.includes("def cutRoots : List Word := "+sourceRoots+"\n"));
  add("Generic audit expands all exact roots",B.genericAudit.includes("∉ "+sourceRoots));
  const literal="["+I.quadruples.map(p=>"("+p.map(JSON.stringify).join(",")+")").join(",")+"]";
  add("Actual source emits all exact quadruples",B.actualSource.includes("def twentyTwoQuadruples : List (Word × Word × Word × Word) := "+literal+"\n"));
  add("Actual audit expands the exact 22 quadruples",B.actualAudit.includes("∈ "+literal));
  return {rank_nodes:I.rank_nodes.length,rank_edges:edges,cut_roots:I.cut_roots.length,max_rank:3,incoming:raw.length,
    surviving_quadruples:I.quadruples.length,NG:ng,GG:gg,parity};
}
function checkCenterSource(I,B,C,add) {
  const pinEq=(s,p)=>JSON.stringify(H.textPin(s))===JSON.stringify(p);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),trim=s=>s.replace(/\s+/g," ").trim();
  const g=U.signature(B.genericSource,I.generic.endpoint),a=U.signature(B.actualSource,I.actual.endpoint),p=U.signature(I.parent_source,I.parent_endpoint);
  function auditSig(s){const x=s.replace(/^example\b/m,"theorem audit_type");return U.signature(x.slice(0,x.lastIndexOf(":="))+" := by\n skip\n","audit_type");}
  const ga=auditSig(B.genericAudit),aa=auditSig(B.actualAudit),pa=auditSig(I.parent_audit);
  for(const[k,s]of Object.entries({genericSource:B.genericSource,genericAudit:B.genericAudit,actualSource:B.actualSource,actualAudit:B.actualAudit}))
    add(k+" exact emitted pin",pinEq(s,I.expected[k]),I.expected[k]);
  add("Generic public endpoint has exactly eight arguments",g.names.length===8,{names:g.names});
  add("Actual public endpoint preserves all twenty-four parent arguments",eq(a.names,p.names)&&a.names.length===24&&a.binderText===p.binderText);
  add("Generic imported audit checks all eight typed arguments",ga.binderText===g.binderText);
  add("Actual imported audit checks the original twenty-four typed arguments",aa.binderText===a.binderText);
  add("The entire actual parent is the first conclusion conjunct",a.returnType==="("+p.returnType+") ∧\n"+B.extra);
  add("The entire expanded parent audit is the first conclusion conjunct",aa.returnType==="("+pa.returnType+") ∧\n"+B.auditExtra);
  const marker="                    ∃ (q17 : Nat → Nat) (Q17 : Nat),\n";
  function inverse(old,now,record,isAudit){
    const at=old.indexOf(marker)+marker.length;
    const suf=isAudit?I.actual.suffix.replace("twentyTwoQuadruples",B.quadruple_literal):I.actual.suffix;
    const current="                      ("+record+") ∧\n                      "+suf+"))";
    const previous=old.slice(at);
    return U.one(now,current,previous,"q17 full-record inverse");
  }
  add("New source record has exact parent inverse",inverse(I.parent_extra,B.extra,B.retained_q17_record,false)===I.parent_extra);
  add("New expanded audit record has exact parent inverse",inverse(I.parent_audit_extra,B.auditExtra,B.retained_q17_audit_record,true)===I.parent_audit_extra);
  add("Every public type is delimiter balanced",[g.source_type,a.source_type,ga.source_type,aa.source_type].every(s=>U.balanced(s)));
  add("Generic audit expands the source cut table literally",ga.returnType===g.returnType.replace("cutRoots",JSON.stringify(I.cut_roots)));
  add("The new audit has no unexpanded finite-table aliases",!/\b(cutRoots|twentyTwoQuadruples|twentyTriples|thirteenPairs|twelvePrefixes|fiveQuadruples|sixPairs|forkSources|retainedTriples|retainedQuadruples)\b/.test(B.actualAudit));
  add("Each module exposes only its declared full endpoint",
    eq([...B.genericSource.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[I.generic.endpoint])&&
    eq([...B.actualSource.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[I.actual.endpoint]));
  add("Each audit invokes the complete endpoint exactly once",
    U.count(B.genericAudit,I.generic.module+"."+I.generic.endpoint+" "+g.names.join(" "))===1&&
    U.count(B.actualAudit,I.actual.module+"."+I.actual.endpoint+" "+a.names.join(" "))===1);
  add("Both complete audit examples precede their axiom queries",
    [B.genericAudit,B.actualAudit].every(s=>s.indexOf("example")<s.indexOf("#print axioms")));
  add("Actual direct imports bind parent, new finite supplier and accepted outer-eighteen API",
    eq([...B.actualSource.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[
      "P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingClockFork",I.generic.module,"P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111"]));
  add("Generic imports only the established six-rank source",
    eq([...B.genericSource.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]));
  for(const[k,v]of Object.entries(I.accepted_api_sources)){
    add("Accepted API body "+k+" is exact",pinEq(v.text,v.pin),v.pin);
  }
  const F=I.accepted_api_sources["P196.Foundations.LychrelDigitSums"].text;
  const clock=I.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111"].text;
  const admissible=U.decl(F,"Admissible");
  add("Center parity uses the exact fifth Admissible field",admissible.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")&&U.count(I.actual.proof,".2.2.2.2")===5);
  add("Admissibility supplies the zero-index room directly",I.actual.proof.includes("((h16U 0 hAU.1).trans hUOuter)"));
  const helperNames=["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"];
  for(const n of helperNames){
    add("Literal six-rank helper "+n+" matches reviewed source",U.decl(B.genericSource,n)===U.decl(I.six_rank_supplier_source,n));
    add("Literal six-rank helper "+n+" has its original provenance",pinEq(U.decl(B.genericSource,n),I.copy_provenance[n]));
  }
  for(const n of ["canonical_previous_six","outer_nine_to_ten_grows"]){
    add("Literal parent helper "+n+" is unchanged",U.decl(B.actualSource,n)===U.decl(I.parent_source,n));
    add("Literal parent helper "+n+" carries exact R1 provenance",pinEq(U.decl(B.actualSource,n),I.copy_provenance[n].helper));
  }
  add("The repaired R1 outer-nine helper has no removed trailing decide",!U.decl(B.actualSource,"outer_nine_to_ten_grows").includes("rw [hOuter]\n      decide"));
  add("No public source proof invokes broad-context omega",!/\bomega\b/.test(I.actual.proof));
  add("The three new arithmetic helpers each isolate a small context",
    ["time_lower_from_seventeen","earlier_eighteen_time_room","u_width_at_current_eighteen"].every(n=>U.signature(B.actualSource,n).names.length<=6)&&U.count(I.actual.arithmetic_helpers,"omega")===3);
  add("New source contains no admission or untrusted native tactic",
    !/^\s*(?:axiom|opaque)\b/m.test(B.genericSource+B.actualSource)&&
    !/\b(?:sorry|admit|native_decide|unsafe)\b/.test(B.genericSource+B.actualSource));
  add("No bare by_contra is introduced",!/\bby_contra\b/.test(B.genericSource+B.actualSource));
  add("Original resource options remain the reviewed finite-source settings",
    [B.genericSource,B.actualSource].every(s=>s.includes("set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000")));
  add("Original actual premise vector is not strengthened",!a.binderText.includes("18")&&!a.binderText.includes("q18")&&!a.binderText.includes("M1"));
  add("The whole inherited M1=2 guard remains conclusion-side",B.extra.includes("(columnSum m N 1 = 2 →")&&B.extra.endsWith("L ≠ 18))"));
  add("The retained conclusion-side r6 and current sixth-column guard are intact",
    I.parent_extra.slice(0,I.parent_extra.indexOf("∃"))===B.extra.slice(0,B.extra.indexOf("∃")));
  add("No equality selects an F5 alternative or assigns M-back6 in the new suffix",
    !/\b(?:columnSum f|carry \(columnSum m)\b/.test(I.actual.suffix)&&!I.actual.suffix.includes("F5"));
  add("Same parent is invoked exactly once with the twenty-four original arguments",
    U.count(I.actual.proof,"ActualElevenOlderThirdGrowingClockFork.actual196_older_third_growing_clock_fork")===1&&
    I.actual.proof.includes(p.names.join(" ")));
  add("Actual predecessor is constructed at the SAME clock t-18",
    I.actual.proof.includes("canonical_previous_six (t-17) q17 Q17 hTime.1 h17")&&
    I.actual.proof.includes("simpa only [Nat.sub_sub] using h18Before"));
  add("Time room comes from existing current width and accepted numeric bound",
    I.actual.proof.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&
    I.actual.proof.includes("time_lower_from_seventeen t L L0 hL17 hLL0 hUpper"));
  add("New finite obstruction uses all eight arguments at exact time t-18",
    I.actual.proof.includes("196 (t-18) (by decide) hTime.2.1 q18 Q18 h18 hQ18Six"));
  add("No fresh future-cover or older-width premise is assumed",
    !/\b(?:have|let) h(?:Assume|Future|Free)\b/.test(I.actual.proof)&&
    I.actual.proof.includes("have hLL0 : L = L0"));
  add("All current q17 records and original clock alternatives are returned unchanged",
    I.actual.proof.includes("q17, Q17, ⟨h17, hQ17, h17Width, h1716, hTriples, hFork⟩, ?_⟩"));
  const n18=U.signature(clock,"numeric_outer_eighteen_predecessor");
  add("Accepted outer-eighteen supplier has exactly nine arguments",n18.names.length===9,{names:n18.names,header:n18.header});
  add("Accepted supplier returns SAME width and actual nongrowth",
    trim(n18.returnType)==="6 ≤ X ∧ U = X ∧ columnSum b X 0 = 9 ∧ carry (columnSum b X) X = 0 ∧ carry (columnSum b X) (X-1) = 0");
  add("Accepted nine-argument call uses q18 and its actual successor q17",
    I.actual.proof.includes("(orbit 196 (t-18)) q18 q17 Q18 Q17 h18 h17Step")&&
    I.actual.proof.includes("(Nat.le_trans (by decide : (6 : Nat) ≤ 8) hQ17) h17Outer"));
  add("q17 successor time is rewritten using an explicit isolated equality",
    I.actual.proof.includes("change Canonical (orbit 196 (t-18+1)) q17 Q17")&&
    I.actual.proof.includes("simpa only [hTime.2.2] using h17"));
  add("NG widths follow literal nextWidth and three zero carries",
    ["h16Width","h17Width","h18Width"].every((n,i)=>I.actual.proof.includes("simpa [nextWidth, h"+(16+i)+"Zero] using "+n)));
  add("GG widths follow both actual growth carries before numeral cancellation",
    I.actual.proof.includes("simpa [nextWidth, h16G] using h16Width.symm")&&
    I.actual.proof.includes("simpa [nextWidth, h17G] using h17Width.symm")&&
    U.count(I.actual.proof,"Nat.add_right_cancel")===2);
  add("Width18 is introduced only as a contradiction assumption",
    U.count(I.actual.proof,"intro hL18")===2&&
    U.count(I.actual.proof,"u_width_at_current_eighteen L N U0 hLN hNU hL18")===2);
  add("All five center contradictions use exact zero-not-one equality terms",
    U.count(I.actual.proof,"exact (by decide : (0 : Nat) ≠ 1) (")===5);
  add("NG branch retains all four possible odd center positions",
    I.actual.proof.includes("rcases hOdd with hOddU | hOdd16 | hOdd17 | hOdd18"));
  add("GG branch uses the actual q18 center4 at width9",
    I.actual.proof.includes("have h18Nine : Q18 = 9 := hQ1817.trans h17Nine")&&
    I.actual.proof.includes("(show (4 : Nat) = 9-1-4 from by decide)"));
  add("The final actual witness retains canonical, width, carry, edge, table and exclusion",
    I.actual.proof.includes("exact ⟨q18, Q18, h18,")&&
    I.actual.proof.includes("h1817, hQuads, hFinal.2.2⟩"));
  add("The whole parent independent report is authentic",
    pinEq(C.parent_peer_raw,I.authorities.parent_independent_report));
  const peer=JSON.parse(C.parent_peer_raw);
  add("Parent peer status is source/API/math PASS with no native claim",
    peer.passed===1714&&peer.findings_count===24&&peer.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
  add("Parent peer identifies exact current R1 source",
    JSON.stringify(peer.current_source).includes(I.authorities.parent_source.git_blob)&&
    JSON.stringify(peer.current_source).includes(I.authorities.parent_source.sha256));
  add("The six-rank prior peer body is bound without rerunning its review",
    H.textPin(C.six_peer_raw).git_blob===I.authorities.six_rank_supplier_review);
  const api={
    numeric_width:U.signature(F,"numeric196_width_bounds").header,
    canonical_admissible:U.signature(F,"canonical_admissible").header,
    outer_small:U.signature(F,"outer_small_no_overflow").header,
    outer_large:U.signature(F,"outer_large_overflow").header,
    numeric_outer_eighteen:n18.header
  };
  return{actual_arguments:a.names,generic_arguments:g.names,
    parent_source:I.authorities.parent_source,parent_audit:I.authorities.parent_audit,
    exact_helpers:Object.keys(I.copy_provenance),accepted_api_headers:api,
    parent_scope_preserved:true,new_scope:I.scope};
}
return function runCenterAuthor(input,built,context) {
  const checks=[];
  function add(name,passed,evidence){checks.push({name,passed,...(evidence===undefined?{}:{evidence})});if(!passed)throw Error("Author check failed: "+name);}
  const finite=checkCenterFinite(input,built,add),source=checkCenterSource(input,built,context,add);
  const findings=[
    "The entire source-reviewed R1 actual24 statement is retained as the first conjunct; original binders and every inherited conclusion are unchanged.",
    "The new branch is guarded by the inherited r=6, current sixth-column14, third H-prefix, and growing M1=2 conclusion conditions. The separate nongrowing family is untouched.",
    "The canonical predecessor is SAME q18 at t-18. Its successor is the retained q17; the proof derives time room from L>=17 and the accepted numeric196 width upper bound.",
    "The new rank certificate contains all88 rows and all58 edges, not a truncated search. Every32 cut root has rank at most3 and is impossible after time3.",
    "The exact reviewed numeric_six_time_le_rank and two width helpers are copied literally. This includes the width-six boundary rather than assuming a predecessor always retains six columns.",
    "The complete incoming map of all20 prior triples has54 q18 possibilities. Exactly32 rank-cut possibilities are removed, leaving all22 correlated quadruples.",
    "The 22 quadruples contain12 nongrowing/nongrowing and10 growing/growing parent-clock cases. Their exact U/q16/q17/q18 correlations are preserved.",
    "In the first case, outer coefficients5,2,1 imply actual nongrowth and equality of the four widths.",
    "In the second case, q17 outer18 invokes the exact accepted nine-argument predecessor theorem. It supplies q18 nongrowth and Q18=Q17; outer nine alone is not treated as a clock proof.",
    "The repaired outer-nine-to-ten helper is copied from the R1 source. Its original trailing decide history is not reintroduced.",
    "The growing widths are derived from actual nextWidth equations, with typed numeral cancellation. No clock is inferred merely from a recurring outer pair.",
    "L=N+4 and N=U0+3 give U0=11 only inside the conditional L=18 contradiction.",
    "Every first-case quadruple has an odd fifth coefficient at one of four width-eleven centers. Admissible center parity supplies the contradiction.",
    "Every second-case quadruple has odd q18 coefficient4 at width9. This is the center and contradicts the same exact Admissible field.",
    "All five final parity contradictions use explicit equality transport from zero to one. No broad-context omega is used in the new public actual proof.",
    "All J/K/M/S/V/W/X/Y/Z/U/q16/q17 records remain SAME witnesses. q18 is the only newly appended canonical predecessor.",
    "Both inherited F5 alternatives remain; no new assertion constrains M-back6.",
    "The complete definition-expanded imported audits check full8 and full24 endpoint types, then query each endpoint's axioms.",
    "The proof excludes L=18 only in the growing branch. It does not prove overall width19, eliminate the nongrowing branch, or establish a persistent cycle.",
    "Exploratory bounded graphs and full-word diagnostics are not assumptions or finite-row generators for this certificate.",
    "The parent independent1714+24 and six-rank independent1766+25 records are authenticated authority inputs, not rerun or newly counted here.",
    "All current work is source and DATA only. Lean elaboration, native compile/replay/audit, provider acquisition, activation and ref mutation remain zero."
  ];
  return {schema:"p196-growing-center-obstruction-author-review-v1",status:"PASS_SOURCE_DATA_NATIVE_PENDING",
    passed:checks.length,failed:0,findings_count:findings.length,
    source_pins:input.expected,scope:input.scope,finite_certificate:finite,source_contract:source,checks,findings};
};
