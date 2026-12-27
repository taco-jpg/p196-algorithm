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


return function check(input,b){
 const checks=[],eq=(a,c)=>JSON.stringify(a)===JSON.stringify(c);
 function ok(name,p,evidence){checks.push({name,passed:!!p,...(evidence===undefined?{}:{evidence})});if(!p)throw Error(name);}
 function pin(raw,p){const h=H.textPin(raw);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);}
 function asig(raw){const t=raw.replace(/^example\b/m,"theorem audit_example");return U.signature(t.slice(0,t.lastIndexOf(":="))+" := by\n skip\n","audit_example");}
 const g=U.signature(b.genericSource,input.generic.endpoint),a=U.signature(b.actualSource,input.actual.endpoint),parent=U.signature(input.parent_source,"actual196_older_third_growing_sixth"),pa=asig(input.parent_audit);
 for(const kind of ["generic","actual"]){
  const src=b[kind+"Source"],audit=b[kind+"Audit"],meta=b[kind+"Metadata"],sig=kind==="generic"?g:a,ex=asig(audit);
  ok(kind+" exact source",pin(src,input.expected[kind+"Source"]));
  ok(kind+" exact audit",pin(audit,input.expected[kind+"Audit"]));
  ok(kind+" complete metadata pins",pin(src,meta.source)&&pin(audit,meta.audit));
  ok(kind+" one full public endpoint",(src.match(/^theorem /gm)||[]).length===1&&meta.endpoints.length===1);
  ok(kind+" exact full arity",sig.names.length===(kind==="generic"?8:24)&&meta.endpoints[0].argument_count===sig.names.length);
  ok(kind+" complete public header",meta.endpoints[0].complete_public_header===sig.header);
  ok(kind+" exact audit binders",ex.binderText===sig.binderText);
  ok(kind+" exact all-argument audit application",audit.includes(input[kind].module+"."+input[kind].endpoint+" "+sig.names.join(" ")));
  ok(kind+" exact fully-qualified axiom query",audit.endsWith("#print axioms "+input[kind].module+"."+input[kind].endpoint+"\n"));
  ok(kind+" no proof shortcuts",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|Lean\.ofReduceBool/.test(src));
  ok(kind+" balanced full types",U.balanced(sig.source_type)&&U.balanced(ex.source_type));
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok(kind+" exact bounded option "+opt,src.includes(opt));
 }
 ok("Generic exact accepted rank supplier import",eq(b.genericMetadata.literal_imports,["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 ok("Actual only exact parent and new cut supplier",eq(b.actualMetadata.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingSixth",input.generic.module]));
 ok("Actual original24 binder inverse",a.binderText===parent.binderText&&a.binderText===U.signature(input.original_accepted_source,"actual196_older_incoming_forks").binderText);
 ok("Actual complete parent source inverse",a.returnType===("("+parent.returnType+") ∧\n"+b.extra).trim());
 ok("Actual complete parent audit inverse",asig(b.actualAudit).returnType===("("+pa.returnType+") ∧\n"+b.auditExtra).trim());
 ok("Fresh M record literal preserved",b.extra.includes("("+b.retained_M_record+") ∧"));
 ok("Whole prior J/K witness prefix preserved",b.extra.trim().startsWith(input.parent_extra.trim().slice(0,input.parent_extra.indexOf("        ∃ (m : Nat → Nat)"))));
 const forkLiteral=/^def forkSources : List Word := (\[.*\])$/m.exec(input.fork_source)[1];
 ok("Fresh M table literal audit expansion exact",U.one(b.auditExtra,forkLiteral,"OldestFiveIncomingFork.forkSources","fresh inverse")===b.extra);
 ok("Actual audit has no named fork table",!b.actualAudit.includes("OldestFiveIncomingFork.forkSources"));
 ok("Generic audit expands all five cut roots",asig(b.genericAudit).returnType==="wordPrefix (columnSum d L) 5 ∉ "+JSON.stringify(input.cut_roots));
 ok("Generic public time and width domain exact",eq(g.names,["n","t","hn","ht","d","L","hd","hL"])&&g.binderText.includes("(ht : 3 ≤ t)")&&g.binderText.includes("(hL : 5 ≤ L)"));
 ok("No actual new past-row or clock premise",!a.binderText.includes("(s :")&&!a.binderText.includes("t-9")&&!a.binderText.includes("columnSum d L 5"));
 const peer=JSON.parse(input.parent_independent_review);
 ok("Genuine parent review exact",pin(input.parent_independent_review,input.authorities.parent_review)&&peer.passed===335&&peer.findings_count===22);
 ok("Corrected parent source exact",H.textPin(input.parent_source).git_blob==="5f5bc7468821cf7c5b89569ed8e6ca5285811832");
 ok("Corrected parent fully expanded audit exact",H.textPin(input.parent_audit).git_blob==="88b2b1ee4af487533ae996bded0681ecbad966c5");
 for(const [mod,v]of Object.entries(input.accepted_api_sources))ok("Exact supplied accepted API "+mod,pin(v.content,v));
 ok("Foundation exact",H.textPin(input.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ok("Original accepted OlderForks exact",H.textPin(input.original_accepted_source).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798");
 ok("Existing sixteen fork exact",H.textPin(input.fork_source).git_blob==="b86bc6d045313f30674ea7ec55da082d1db95c76");
 const inverse=new Function(input.inverse_program)(),code=w=>w.reduce((x,d)=>19*x+d,1);
 const rows=input.rank_nodes,byWord=new Map(rows.map(r=>[JSON.stringify(r.word),r.rank]));
 ok("Exactly eleven certificate nodes",rows.length===11&&byWord.size===11);
 ok("Exactly five roots",input.cut_roots.length===5);
 ok("Generic root definition exactly matches complete audit",b.genericSource.includes("def cutRoots : List Word := "+JSON.stringify(input.cut_roots)));
 ok("Source tree has exactly the eleven certificate nodes",U.count(U.decl(b.genericSource,"rankTree"),"RankTree.node")===11);
 ok("No certificate rank exceeds2",rows.every(r=>Number.isInteger(r.rank)&&0<=r.rank&&r.rank<=2));
 for(const r of rows){
  const pred=inverse.prefixPredecessors(r.word);
  ok("Complete accepted inverse row "+JSON.stringify(r.word),eq(pred,r.predecessors),pred);
  ok("Every predecessor rank strictly smaller "+JSON.stringify(r.word),pred.every(w=>byWord.has(JSON.stringify(w))&&byWord.get(JSON.stringify(w))<r.rank));
  ok("Exact tree source literal "+JSON.stringify(r.word),b.genericSource.includes("RankTree.node "+code(r.word)+" "+JSON.stringify(r.word)+" "+r.rank));
  const w=r.word;
  ok("Accepted width-conflict contract "+JSON.stringify(w),w.length===5&&(w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]));
 }
 for(const root of input.cut_roots)ok("Root rank at most2 "+JSON.stringify(root),byWord.has(JSON.stringify(root))&&byWord.get(JSON.stringify(root))<=2);
 ok("Rank closure checks complete executable predecessors",b.genericSource.includes("CheckedRows rankTree SevenColumn.prefixPredecessors"));
 ok("Rank proof reuses accepted numerical theorem",b.genericSource.includes("EarlierFiveAncestryCuts.numeric_time_le_rank\n    rankTree checked_rows checked_widths n hn t d L r hd hL hRank"));
 ok("No new mathematical necessity bridge",U.count(b.genericSource,"numeric_time_le_rank")===1&&!b.genericSource.includes("induction t"));
 ok("Generic width predicate matches accepted theorem",b.genericSource.includes("EarlierFiveAncestryCuts.shortWidthConflict w = true"));
 const forks=JSON.parse(forkLiteral),survivors=forks.filter(w=>!input.cut_roots.slice(0,3).some(v=>eq(v,w)));
 ok("Thirteen original M candidates remain, no realization claim",forks.length===16&&survivors.length===13);
 for(const p of forks){
   const pred=inverse.prefixPredecessors(p),saved=input.fixed_inputs.five_inverse.find(r=>eq(r.M,p));
   ok("Existing M prefix complete row "+JSON.stringify(p),!!saved&&eq(pred,saved.S));
   ok("Growing earlier source shape "+JSON.stringify(p),pred.every(s=>s[0]!==9||(p[1]===2&&p[2]===8&&((p[3]===5&&p[4]===6)||(p[3]===14&&p[4]===15)))));
 }
 ok("Seventeen-fourteen corner unique after exclusions",eq(survivors.filter(w=>w[2]===17&&w[3]===14),[[10,11,17,14,6]]));
 let sixEdges=0;
 for(const row of input.fixed_inputs.six_inverse){
  const pred=inverse.prefixPredecessors(row.M);sixEdges+=pred.length;
  ok("Exact retained sixth-prefix relation "+JSON.stringify(row.M),eq(pred,row.S));
 }
 ok("All32 retained sixth-prefix inputs represented",input.fixed_inputs.six_inverse.length===32&&sixEdges===62);

 function parseTree(raw){
  const d=U.decl(raw,"rankTree"),ts=d.slice(d.indexOf(":=")+2).match(/RankTree\.(?:node|empty)|\d+|[()[\],]/g);let i=0;
  function parse(){
    if(ts[i]==="("){i++;const r=parse();if(ts[i++]!==")")throw Error("Rank tree closing token");return r;}
    if(ts[i]==="RankTree.empty"){i++;return null;}
    if(ts[i++]!=="RankTree.node")throw Error("Rank tree node token");
    const pivot=+ts[i++];if(ts[i++]!=="[")throw Error("Rank word token");
    const word=[];while(ts[i]!=="]"){if(ts[i]!==",")word.push(+ts[i]);i++;}i++;
    const rank=+ts[i++],left=parse(),right=parse();return{pivot,word,rank,left,right};
  }
  const tree=parse();if(i!==ts.length)throw Error("Unused rank tree tokens");return tree;
 }
 function lookup(tree,w){let n=tree,k=code(w);while(n){if(k<n.pivot)n=n.left;else if(k>n.pivot)n=n.right;else return eq(w,n.word)?n.rank:null;}return null;}
 for(const short of ["EarlierFiveAncestryCuts","NeighborFiveRankCertificate","GrandparentNongrowthFiveCuts"]){
  const raw=input.accepted_api_sources["P196.Direct196Nongrowth."+short].content,t=parseTree(raw);
  for(const row of input.existing_rank_lookup_data)for(const s of row.S)ok("Existing "+short+" lookup "+JSON.stringify(s.word),lookup(t,s.word)===s.ranks[short]);
 }
 const s=b.actualSource,proof=input.actual.proof,helpers=input.actual.helpers,ret=b.extra;
 ok("Whole parent returned first",proof.includes("refine ⟨hCurrent, ?_⟩"));
 ok("SAME J/K/M retained before decomposition",proof.includes("refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, ?_⟩"));
 ok("Existing M source record consumed exactly",proof.includes("hm, _hKN, _hLN, hN13, hL17, hMP, _hmG, _hMK")&&proof.includes("_hMatch, _hM5, _hMNext, _hMCases"));
 ok("M and S rank calls use the actual times",proof.includes("196 (t-8) (by decide) (by omega) m N hm (by omega)")&&proof.includes("196 (t-9) (by decide) (by omega) s P hs (by omega)"));
 ok("Actual time bound derived from canonical width",proof.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&proof.includes("(orbit 196 t) d z L Q hd hz")&&proof.includes("have ht19 : 19 ≤ t := by omega"));
 ok("Three M exclusions preserved explicitly",input.cut_roots.slice(0,3).every(w=>ret.includes("wordPrefix (columnSum m N) 5 ≠ "+JSON.stringify(w))));
 ok("Two earlier silent-nine exclusions preserved explicitly",input.cut_roots.slice(3).every(w=>ret.includes("wordPrefix (columnSum s P) 5 ≠ "+JSON.stringify(w))));
 ok("Corner conclusion keeps both original guards",ret.includes("(columnSum m N 2 = 17 → columnSum m N 3 = 14 →\n            wordPrefix (columnSum m N) 5 = [10,11,17,14,6])"));
 ok("Corner proof uses existing16 membership",proof.includes("(List.all_eq_true.mp fork_corner_cases) (wordPrefix (columnSum m N) 5) hMP"));
 ok("New S is canonical actual t-9",proof.includes("canonical_exists (orbit 196 (t-9))")&&proof.includes("(orbit_positive 196 (by decide) (t-9))"));
 ok("Exact t-9 to t-8 normalization",proof.includes("rw [show t-9+1 = t-8 by omega]"));
 ok("Canonical step retains original M",proof.includes("have hmStep : Canonical (step (orbit 196 (t-9))) m N")&&proof.includes("exact hm"));
 ok("S-to-M representation uses actual supplied S",proof.includes("(orbit 196 (t-9)) s (columnSum s P) P hs (fun _ _ => rfl)"));
 ok("Same output representation identifies original M",proof.includes("(step (orbit 196 (t-9))) v m (nextWidth (columnSum s P) P) N hv hmStep"));
 ok("S width12 derived in both cases",proof.includes("have hP12 : 12 ≤ P := by\n    unfold nextWidth at hw\n    split at hw <;> omega"));
 ok("Full actual S-to-M pointwise transport retained",ret.includes("∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i"));
 ok("Transport uses both representation equalities",proof.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
 ok("Full six prefix relation retained",ret.includes("wordPrefix (columnSum s P) 6 ∈\n              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6)"));
 for(const k of [5,6])ok("Exact accepted actual inverse call at "+k,proof.includes("actual_mem_prefixPredecessors (columnSum s P) P "+k+" hsAdm (by decide) (by omega)")&&proof.includes("simpa only [hPrefix"+k+"] using hAt"));
 ok("Both F5 alternatives remain literal in retained M witness",ret.includes("columnSum f U 5 = 6")&&ret.includes("columnSum f U 5 = 15"));
 ok("No new assignment to M-back6",!input.actual.additional_conclusion.includes("backCarry (columnSum m N) N 6"));
 const clock=U.signature(s,"outer_ten_clocks");
 ok("Clock helper exact four actual arguments",eq(clock.names,["q","P","ha","hOuter"]));
 ok("Clock helper actual outer10 target",clock.binderText.includes("(hOuter : nextColumns q P 0 = 10)"));
 ok("Clock helper outer5 nongrowth retained",clock.returnType.includes("(q 0 = 5 ∧ carry q P = 0 ∧ carry q 1 = 0 ∧ backCarry q P 1 = 0)"));
 ok("Clock helper outer9 growth retained",clock.returnType.includes("(q 0 = 9 ∧ carry q P = 1 ∧ carry q 1 = 0 ∧ backCarry q P 1 = 1)"));
 ok("Clock proof uses actual low and reflected equations",helpers.includes("column_equation q 0")&&helpers.includes("back_column_equation q P 0 ha.2.2.2.1 ha.1"));
 ok("Clock proof uses actual binary outer carry",helpers.includes("carry_bounded q P ha.2.2.1 P (Nat.le_refl P)"));
 ok("Nongrowing outer equation exact",helpers.includes("change nextColumns q P 0 + 10 * (carry q 1 + carry q P) =\n      2 * q 0 + 0 + backCarry q P 1 at hEmit"));
 ok("Growing outer equation exact accepted API",helpers.includes("next_column_overflow_outer q P ha.1 hOne"));
 ok("M0=10 comes from existing fork contract",proof.includes("OldestFiveIncomingFork.checked_fork_rows.2")&&proof.includes("change columnSum m N 0 = 10 at hM0"));
 ok("Clock input uses SAME S-to-M actual edge",proof.includes("((hSM 0 (by omega)).trans hM0)"));
 ok("Nongrowing width proven from exact nextWidth",proof.includes("have hPN : P = N := by simpa [nextWidth, hSZ] using hw"));
 ok("Growing width proven from exact nextWidth",proof.includes("have hNP : N = P+1 := by simpa [nextWidth, hSG] using hw.symm"));
 ok("No silent-nine deletion",proof.includes("exact Or.inr ⟨hS0, hSG, hNP, hSLow, hSBack, hShape hS0⟩"));
 ok("Growing earlier shape uses complete predecessor set",helpers.includes("(SevenColumn.prefixPredecessors p).all")&&proof.includes("(wordPrefix (columnSum s P) 5) hPred5"));
 ok("Both allowed growing-M pairs retained",ret.includes("(columnSum m N 3 = 5 ∧ columnSum m N 4 = 6)")&&ret.includes("(columnSum m N 3 = 14 ∧ columnSum m N 4 = 15)"));
 ok("No added native or host work",input.scope.host===0&&input.scope.native===0&&input.scope.provider_original===0&&input.scope.controller===0&&input.scope.refs===0);
 const findings=[
 {id:1,topic:"Existing suppliers",finding:"The exact accepted PrefixInverse, ActualPrefix and numerical rank APIs are reused. The three older rank tables contain no bound for the immediate26 predecessor prefixes."},
 {id:2,topic:"Bounded certificate",finding:"Only eleven explicitly named five-prefix rows form the new certificate. Each is checked against the entire accepted executable predecessor function, including empty rows."},
 {id:3,topic:"Three M obstructions",finding:"The three removed M words each have a unique predecessor, a unique second predecessor, and then an empty complete predecessor set. Their rank is2."},
 {id:4,topic:"Earlier silent-nine obstruction",finding:"S-prefixes[9,12,14,18,6] and[9,12,14,18,15] have empty complete inverse sets. Other silent-nine alternatives are preserved."},
 {id:5,topic:"Width-independent necessity",finding:"The new generic source applies the already-established numerical time/rank theorem with the exact accepted five-prefix width predicate. No new Foundation-to-inverse bridge is assumed."},
 {id:6,topic:"Public generic scope",finding:"The public full8 theorem requires positive n, actual canonical orbit row, time>=3 and width>=5. It excludes the five literal roots, without claiming full-word realizability of survivors."},
 {id:7,topic:"Complete audits",finding:"The generic imported audit expands the five cut roots; the actual audit retains the complete parent expansion and expands the one fresh sixteen-row M membership."},
 {id:8,topic:"Original actual interface",finding:"All24 original arguments remain byte-identical to accepted OlderForks and the immediate15ad parent. r6,D5=14,H-prefix8 remain conclusion-side guards."},
 {id:9,topic:"Whole parent retained",finding:"The complete immediate parent, the prior J/K correlated record and the entire M record are preserved literally before the new constraints."},
 {id:10,topic:"SAME M",finding:"The proof applies the rank theorem to the previously returned canonical M at t-8. No new M, J or K is selected."},
 {id:11,topic:"Earlier actual row",finding:"The new S is a canonical representation of the actual orbit at t-9. Numeric positivity supplies existence, and exact time normalization joins its step to the retained M."},
 {id:12,topic:"Canonical transport",finding:"representation_next and canonical_columns_agree give both the exact nextWidth and every S-to-M coefficient equality."},
 {id:13,topic:"Internal room",finding:"The retained N>=13 implies S width P>=12 in either growth case. All five/six-prefix applications therefore meet their original domains internally."},
 {id:14,topic:"History age",finding:"The current canonical width bound gives t>=19. Both actual times t-8 and t-9 satisfy the generic time>=3 premise without a new caller hypothesis."},
 {id:15,topic:"Thirteen remaining M candidates",finding:"Three words are removed from the retained sixteen-word fork. This leaves thirteen necessary candidates, with no assertion that any is globally realized."},
 {id:16,topic:"Correlated corner",finding:"If M2=17 and M3=14, the complete original fork and three history exclusions force exactly M-prefix[10,11,17,14,6]."},
 {id:17,topic:"Exact outer clocks",finding:"Actual outer emission10 implies either S0=5,nongrowth,P=N,low1=back1=0; or S0=9,growth,N=P+1,low1=0,back1=1."},
 {id:18,topic:"Growing shape",finding:"The complete accepted inverse rows show that the growing earlier branch requires M1=2,M2=8 and (M3,M4)=(5,6) or(14,15). These remain correlated."},
 {id:19,topic:"Sixth transport",finding:"The returned source preserves complete six-column predecessor membership between SAME S and M. It is a necessary relation with the existing unconstrained inner carry, not a realization certificate."},
 {id:20,topic:"Prior carries",finding:"Both F5=6/15 rows and both matched M5=6/15 alternatives remain in the complete parent/M record. No M-back6 value is introduced."},
 {id:21,topic:"Scope",finding:"This is a bounded history restriction, not a global actual196 exclusion or arbitrary-width census. No native, host, provider-original, controller or ref action occurred."},
 {id:22,topic:"Verification limit",finding:"Author source/data checks and exact source/API inspection only. The Lean sources require independent review and original native verification."}
 ];
 return{schema:"p196-third-earlier-history-author-checks-v1",status:"PASS_AUTHOR_SOURCE_DATA_NATIVE_PENDING",passed:checks.length,failed:0,findings_count:findings.length,checks,findings,complete_rank_rows:rows,remaining_M_candidates:survivors,full_endpoint_table:[...b.genericMetadata.endpoints,...b.actualMetadata.endpoints],source_pins:input.expected,parent_review:input.authorities.parent_review,scope:input.scope};
};
