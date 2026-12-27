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
 const checks=[],findings=[],key=w=>w.join(","),json=x=>JSON.stringify(x);
 function C(name,passed,evidence){if(!passed)throw Error("Author check failed: "+name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
 const eq=(a,b)=>json(a)===json(b), sorted=a=>a.map(x=>json(x)).sort();
 function independentInverse(p){
  let states=[{word:[],x:0,y:0}];
  for(const v of p){
   const next=[];
   for(const st of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)
    if(Math.floor((a+z)/10)===st.y&&v===(a+st.x)%10+(a+z)%10)
     next.push({word:[...st.word,a],x:Math.floor((a+st.x)/10),y:z});
   states=next;
  }
  const non=states.map(s=>s.word).filter(w=>(w[0]??0)>0);
  if(!p.length||p[0]<=0||p[0]>10)return non;
  const a0=p[0]<=9?p[0]+9:9;
  states=[{word:[a0],prev:a0,x:Math.floor(a0/10),y:1}];
  for(const v of p.slice(1)){
   const next=[];
   for(const st of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)
    if(Math.floor((st.prev+z)/10)===st.y&&v===(a+st.x)%10+(st.prev+z)%10)
     next.push({word:[...st.word,a],prev:a,x:Math.floor((a+st.x)/10),y:z});
   states=next;
  }
  return non.concat(states.filter(st=>[0,1].some(z=>Math.floor((st.prev+z)/10)===st.y)).map(st=>st.word));
 }
 const port=new Function(input.inverse_program)(),byWord=new Map(input.rank_nodes.map(x=>[key(x.word),x]));
 C("Input schema",input.schema==="p196-third-six-prefix-history-build-input-v1");
 C("Exact finite certificate scope",input.rank_nodes.length===251&&input.cut_roots.length===34&&input.joint_pairs.length===6);
 C("Unique complete rank nodes",byWord.size===input.rank_nodes.length);
 for(const[module,x]of Object.entries(input.accepted_api_sources)){
  C("Exact accepted source "+module,eq(H.textPin(x.text),x.pin),x.pin);
 }
 const inverseSource=input.accepted_api_sources["P196.Agent104P620Witness.PrefixInverse"].text;
 for(const name of ["noOverflowPred","overflowTailPred","overflowPred","prefixPredecessors"])
  C("Accepted executable inverse definition "+name,inverseSource.includes("def "+name+" "));
 C("Growth terminal carry test retained",inverseSource.includes("overflowTailPred")&&input.inverse_program.includes("carry(prev,z)===y"));
 C("Positive source exterior filter retained",input.inverse_program.includes("filter(s=>(s[0]||0)>0)"));
 const sortedRows=input.rank_nodes.slice().sort((a,b)=>a.word.reduce((v,d)=>19*v+d,1)-b.word.reduce((v,d)=>19*v+d,1));
 function makeTree(rs){if(!rs.length)return null;const m=Math.floor(rs.length/2);return{row:rs[m],left:makeTree(rs.slice(0,m)),right:makeTree(rs.slice(m+1))};}
 const tree=makeTree(sortedRows),code=w=>w.reduce((v,d)=>19*v+d,1);
 function lookup(t,w){if(!t)return null;const c=code(w),d=code(t.row.word);return c<d?lookup(t.left,w):d<c?lookup(t.right,w):eq(t.row.word,w)?t.row.rank:null;}
 for(let i=0;i<sortedRows.length;i++){
  const r=sortedRows[i],pre=port.prefixPredecessors(r.word),ind=independentInverse(r.word);
  C("Complete accepted inverse row "+i,eq(pre,r.predecessors),{word:r.word,rank:r.rank,predecessor_count:pre.length});
  C("Independent carry-state crosscheck "+i,eq(sorted(pre),sorted(ind)));
  C("All inverse edges decrease rank "+i,pre.every(w=>byWord.has(key(w))&&byWord.get(key(w)).rank<r.rank));
  C("Every rank node excludes width6 "+i,r.word.length===6&&(r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]));
  C("Tree whole-word lookup "+i,lookup(tree,r.word)===r.rank);
  const block=`private theorem checked_node_${i} :
    checkRow rankTree SevenColumn.prefixPredecessors ${JSON.stringify(r.word)} ${r.rank} = true := by
  decide
`;
  C("Literal kernel row proof "+i,U.decl(built.genericSource,"checked_node_"+i)===block);
 }
 for(let i=0;i<input.cut_roots.length;i++){
  const w=input.cut_roots[i],r=lookup(tree,w);
  C("Initial root bounded by6 "+i,r!==null&&r<=6,{word:w,rank:r});
 }
 const fork=input.accepted_api_sources["P196.Direct196Nongrowth.OldestFiveIncomingFork"].text;
 const match=/^def forkSources : List Word := (\[.*\])$/m.exec(fork);
 C("Exact accepted16 fork definition exists",!!match);
 const forks=JSON.parse(match[1]);
 C("Exactly16 preexisting M roots",forks.length===16);
 const cut=new Set(input.cut_roots.map(key)),pairs=[],Mroots=[];
 for(const w of forks)for(const a of [6,15]){
  const m=[...w,a],pre=port.prefixPredecessors(m);Mroots.push(m);
  const row=input.fixed_inputs.M_five_and_six.find(x=>eq(x.M,m));
  C("Exact existing M5 row "+key(m),!!row&&eq(row.S,pre),{predecessor_count:pre.length});
  for(const s of pre)if(!cut.has(key(m))&&!cut.has(key(s)))pairs.push([m,s]);
 }
 C("Entire 32-root M6 domain preserved",Mroots.length===32);
 C("Exactly27 M6 roots removed",Mroots.filter(w=>cut.has(key(w))).length===27);
 C("Exactly7 additional S6 roots removed",input.cut_roots.filter(w=>!Mroots.some(m=>eq(m,w))).length===7);
 C("All surviving correlated pairs exact",eq(pairs,input.joint_pairs),input.joint_pairs);
 C("Exactly5 remaining M6 prefixes",new Set(pairs.map(([m])=>key(m))).size===5);
 for(let i=0;i<pairs.length;i++){
  const[m,s]=pairs[i];
  C("Surviving pair belongs to complete inverse "+i,port.prefixPredecessors(m).some(w=>eq(w,s)));
  C("Surviving clock classification "+i,(m[1]===2&&m[5]===15&&s[0]===9&&(s[5]===9||s[5]===18))||(m[1]===11&&s[0]===5));
  C("All remaining M third columns equal8 "+i,m[2]===8);
 }
 C("Both growing S5 alternatives retained",eq(pairs.filter(([m])=>m[1]===2).map(([,s])=>s[5]),[9,18]));
 const g=U.signature(built.genericSource,input.generic.endpoint),a=U.signature(built.actualSource,input.actual.endpoint);
 const p=U.signature(input.parent_source,"actual196_older_third_earlier_history");
 const original=input.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"].text;
 const om=/^theorem ([A-Za-z0-9_']+)/m.exec(original),o=U.signature(original,om[1]);
 C("Full generic8 argument order",eq(g.names,["n","t","hn","ht","d","L","hd","hL"]));
 C("Full actual24 argument order",a.names.length===24&&eq(a.names,p.names));
 C("Original accepted24 binders exact",a.binderText===o.binderText);
 C("Immediate parent24 binders exact",a.binderText===p.binderText);
 C("Entire immediate parent type retained",a.returnType.startsWith("("+p.returnType+") ∧\n"));
 const pa=input.parent_audit.replace(/^example\b/m,"theorem parent_audit");
 const pas=U.signature(pa.slice(0,pa.lastIndexOf(":="))+" := by\n skip\n","parent_audit");
 const aa=built.actualAudit.replace(/^example\b/m,"theorem current_audit");
 const aas=U.signature(aa.slice(0,aa.lastIndexOf(":="))+" := by\n skip\n","current_audit");
 C("Entire expanded parent audit retained",aas.returnType.startsWith("("+pas.returnType+") ∧\n"));
 C("Actual audit original24 binders exact",aas.binderText===a.binderText);
 const marker="          ∃ (s : Nat → Nat) (P : Nat),\n",old=input.parent_extra;
 const i=old.indexOf(marker),oldRecord=old.slice(i+marker.length,-1);
 C("Same S record literal",built.retained_S_record===oldRecord);
 C("Entire S record retained before new conclusion",built.extra.includes("("+oldRecord.trim()+") ∧\n"));
 C("Prior J/K/M guard prefix literal",built.extra.startsWith(old.slice(0,i+marker.length)));
 const auditOld=input.parent_audit_extra,ai=auditOld.indexOf(marker),auditRecord=auditOld.slice(ai+marker.length,-1);
 C("Expanded S record retained",built.retained_S_audit_record===auditRecord&&built.auditExtra.includes("("+auditRecord.trim()+") ∧\n"));
 C("Exact three conclusion-side guards",built.extra.startsWith("    (r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
 C("Both F5 branches retained",built.extra.includes("columnSum f U 5 = 6")&&built.extra.includes("columnSum f U 5 = 15"));
 C("M-back6 unassigned",!built.extra.includes("backCarry (columnSum m N) N 6"));
 C("No fresh canonical S reselection",!input.actual.proof.includes("canonical_exists"));
 C("Same J/K/M/S packed records projected",input.actual.proof.includes("hMNot0, hMNot1, hMNot2, hCorner, s, P, hS⟩")&&input.actual.proof.includes("s, P, hS, ?_⟩"));
 C("Parent supplier called exactly once",U.count(input.actual.proof,"ActualElevenOlderThirdEarlierHistory.actual196_older_third_earlier_history")===1);
 C("Same M actual rank call",input.actual.proof.includes("196 (t-8) (by decide) (by omega) m N hm (by omega)"));
 C("Same S actual rank call",input.actual.proof.includes("196 (t-9) (by decide) (by omega) s P hs (by omega)"));
 C("Both generic calls and no new actual rank premise",U.count(input.actual.proof,"OlderThirdSixPrefixHistoryCuts.numeric_after_seven_excludes")===2&&!a.binderText.includes("rank"));
 C("Canonical current width transport internally retained",input.actual.proof.includes("numeric196_width_bounds t")&&input.actual.proof.includes("(orbit 196 t) d z L Q hd hz).1"));
 C("Time lower bound is sufficient",19-8>=7&&19-9>=7);
 C("Width room is inherited",13>=6&&12>=6&&input.actual.proof.includes("hN13, hL17")&&input.actual.proof.includes("hs, hP12"));
 C("Literal numeral clock contradictions",input.actual.proof.includes("(by decide : (9 : Nat) ≠ 5)")&&input.actual.proof.includes("(by decide : (5 : Nat) ≠ 9)"));
 C("No broad arithmetic clock elimination",!input.actual.proof.slice(input.actual.proof.indexOf("rcases hShape")).includes("omega"));
 const oldTime=U.decl(input.accepted_api_sources["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"].text,"numeric_time_le_rank");
 let expected=oldTime.replace("theorem numeric_time_le_rank","private theorem numeric_six_time_le_rank").replaceAll("shortWidthConflict","sixWidthConflict").replace(/\b5\b/g,"6");
 expected=U.one(expected,"nextColumns q W 3, nextColumns q W 4] =","nextColumns q W 3, nextColumns q W 4, nextColumns q W 5] =","time source prefix");
 expected=U.one(expected,"columnSum d L 3, columnSum d L 4]","columnSum d L 3, columnSum d L 4, columnSum d L 5]","time target prefix");
 expected=U.one(expected,"hagree 3 (by omega), hagree 4 (by omega)]","hagree 3 (by omega), hagree 4 (by omega), hagree 5 (by omega)]","time last projection");
 C("Exact bounded numeric rank transport adaptation",U.decl(built.genericSource,"numeric_six_time_le_rank")===expected,{old:H.textPin(oldTime),current:H.textPin(expected)});
 C("Width conflict helper exact",U.decl(built.genericSource,"conflict_width_seven")===input.generic.width_proof);
 for(const s of ["ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2","have hsix : L = 6","q 0 ≠ q 5 ∨ q 1 ≠ q 4 ∨ q 2 ≠ q 3"])
  C("Width6 symmetry deduction "+s,input.generic.width_proof.includes(s));
 for(const s of ["induction t with","canonical_exists (orbit n t)","representation_next (orbit n t)","canonical_columns_agree","have hW6 : 6 ≤ W","actual_mem_prefixPredecessors q W 6","checkedRows_closed hrows hr hmem","ih e W s he"])
  C("Actual rank transport obligation "+s,expected.includes(s));
 C("Per-node proof constants split resource work",([...built.genericSource.matchAll(/^private theorem checked_node_\d+ :/gm)]).length===251);
 C("Same declared heartbeat cap",U.count(built.genericSource,"set_option maxHeartbeats 4000000")===1&&U.count(built.actualSource,"set_option maxHeartbeats 4000000")===1);
 for(const[k,v]of Object.entries({genericSource:built.genericSource,genericAudit:built.genericAudit,actualSource:built.actualSource,actualAudit:built.actualAudit})){
  C("Whole output pin "+k,eq(H.textPin(v),input.expected[k]),input.expected[k]);
  C("Balanced delimiters "+k,U.balanced(v));
  C("No proof admission or native tactic "+k,!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(v));
 }
 C("Full generic literal audit",!built.genericAudit.includes("∉ cutRoots")&&built.genericAudit.includes(JSON.stringify(input.cut_roots)));
 C("All actual pair definitions expanded",!built.actualAudit.includes("sixPairs")&&!built.actualAudit.includes("OldestFiveIncomingFork.forkSources"));
 C("One exact full audit example each",U.count(built.genericAudit,"\nexample")===1&&U.count(built.actualAudit,"\nexample")===1);
 C("Exactly one public theorem each",([...built.genericSource.matchAll(/^theorem /gm)]).length===1&&([...built.actualSource.matchAll(/^theorem /gm)]).length===1);
 for(const[k,md,s,aud]of [["generic",built.genericMetadata,g,built.genericAudit],["actual",built.actualMetadata,a,built.actualAudit]]){
  C("Complete endpoint metadata "+k,md.full_endpoint_count===1&&md.endpoints.length===1&&md.endpoints[0].complete_public_header===s.header&&md.endpoints[0].source_type===s.source_type);
  C("Exact endpoint arity metadata "+k,md.endpoints[0].argument_count===s.names.length&&eq(md.endpoints[0].argument_names,s.names));
  C("Literal imported audit metadata "+k,md.endpoints[0].definition_expanded_imported_example===aud.slice(aud.indexOf("example"),aud.indexOf("\n#print")).trimEnd()+"\n");
  C("Explicit source-only metadata "+k,md.status==="SOURCE_ONLY_UNCOMPILED"&&md.scope.native===0);
 }
 C("Generic sole accepted import",eq(built.genericMetadata.literal_imports,["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 C("Actual exact two imports",eq(built.actualMetadata.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdEarlierHistory","P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]));
 C("Current parent review remains pending",input.authorities.parent_review_status==="INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING");
 C("Inherited335 review kept separate",input.authorities.inherited_parent_review_status==="INDEPENDENT_SOURCE_REVIEW_335_PLUS_22_PASS_NATIVE_PENDING");
 C("No execution or ref credit",["host","native","provider_original","controller","refs"].every(k=>input.scope[k]===0));
 C("Bounded Root95 inspection has no fetched supplier",input.fixed_inputs.root95_prefix_inspection.bounded_graph_matches.length===0&&input.fixed_inputs.root95_prefix_inspection.new_supplier_fetches===0);
 const findingTexts=[
 "The new actual theorem preserves all24 public arguments, the whole immediate parent, and the same J/K/M/S witnesses.",
 "The restrictions remain conclusion-side under exactly r=6, current D5=14, and the third H-prefix.",
 "The certificate contains251 complete inverse rows, not merely a supplied graph edge subset.",
 "Every row was checked against the accepted recursive inverse and a separately coded iterative carry-state inverse.",
 "The certificate bounds all34 selected roots by rank6; no assertion is made about uncertified roots having infinite history.",
 "Twenty-seven of32 M six-prefix roots are excluded; the fifth-column domains still originate in the original16-row fork table.",
 "Seven additional S six-prefix roots are excluded using the same actual S at t-9.",
 "The six surviving correlated pairs give exactly five M six-prefixes.",
 "All surviving M prefixes have M2=8, excluding the entire M2=17 family under the existing guards.",
 "The M1=2 family forces M=[10,2,8,14,15,15] and S=[9,12,5,9,6,9] or [9,12,5,9,6,18].",
 "The M1=2 family is genuine silent-nine growth with N=P+1; neither S5 option is dropped.",
 "The M1=11 family is nongrowing with P=N and retains all four remaining correlated pairs.",
 "M-back6 is not assigned, and the earlier two F5 alternatives remain literally present.",
 "The new width lemma only excludes width6 by actual reflection symmetry; it does not perform a width census.",
 "Canonical time transport is an explicit six-column adaptation of the accepted five-column proof.",
 "At each successor the target width is at least7, hence the actual predecessor still has at least6 columns.",
 "The actual application derives sufficient time internally from the retained width and canonical196 width bounds.",
 "The existing complete prefix-predecessor relation is used on the same retained S/M edge without new room or growth premises.",
 "The complete imported audits expand every new cut root, every correlated pair, and every inherited fork table occurrence.",
 "The251 row proofs are separate private declarations under unchanged4M heartbeat settings; elaboration success is not asserted.",
 "The bounded depth8 graph contains neither Root95 prefix [2,16,11] nor [11,3,9]; this is not a global absence claim.",
 "The immediate8a789 source dependency is still independent-review/native pending; inherited335+22 applies to its earlier parent only.",
 "All validation here is DATA/source work. No host, Lean, native, original-provider, controller, ref, or admission action occurred."
 ];
 findingTexts.forEach((text,i)=>findings.push({id:i+1,text}));
 return{schema:"p196-third-six-prefix-history-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,
 sources:{generic:H.textPin(built.genericSource),actual:H.textPin(built.actualSource)},audits:{generic:H.textPin(built.genericAudit),actual:H.textPin(built.actualAudit)},
 full_endpoint_count:2,public_arguments:[8,24],parent_packet:input.authorities.parent_packet,certificate:{nodes:251,roots:34,max_rank:6,M_roots_removed:27,S_roots_removed:7,remaining_pairs:input.joint_pairs},
 declared_limits:{maxHeartbeats:4000000,maxRecDepth:100000},execution:{cloud_data:true,host:0,native:0,provider_original:0,refs:0},scope:input.scope};
};
