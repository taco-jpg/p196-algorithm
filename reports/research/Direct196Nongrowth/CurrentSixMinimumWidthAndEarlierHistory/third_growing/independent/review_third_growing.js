const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}


function reviewMathematics(ctx,check){
 const {U,I,files}=ctx, norm=s=>s.replace(/\s+/g,""), eq=(a,b)=>norm(a)===norm(b);
 const g=files["generic/OlderThirdGrowingSixth.lean.txt"].content;
 const a=files["actual/ActualElevenOlderThirdGrowingSixth.lean.txt"].content;
 const gd=U.declarations(g),ad=U.declarations(a);
 const gn="growing_predecessor_of_twelve",an="actual196_older_third_growing_sixth";
 const gs=signature(g,gn),as=signature(a,an),ps=signature(I.parent_source,"actual196_older_third_sixth_fourteen");
 const os=signature(I.accepted_original_source,"actual196_older_incoming_forks");
 function has(id,s,t){check(id,norm(s).includes(norm(t)),{literal:t});}
 function same(id,s,t){check(id,eq(s,t),{actual:U.pin(s),expected:U.pin(t)});}
 function fieldsN(s,n){const out=[];for(let i=1;i<n;i++){const q=split(s,"∧");out.push(strip(q[0]));s=q[1];}out.push(strip(s));return out;}
 function afterExistential(s,literal){check("existential node "+literal,s.startsWith(literal),{literal});return s.slice(literal.length).trim();}
 const genericExpected=String.raw`carry m 5 = backCarry m N 4 ∧
m 5 = 6 + 9 * backCarry m N 5 ∧
carry m 6 = backCarry m N 5 ∧
((m 5 = 6 ∧ carry m 6 = 0 ∧ backCarry m N 5 = 0) ∨
(m 5 = 15 ∧ carry m 6 = 1 ∧ backCarry m N 5 = 1))`;
 same("generic entire result",gs.result,genericExpected);
 check("generic exact seven explicit inputs",JSON.stringify(U.args(gd[gn].header,gn))===JSON.stringify(["m","N","hm","hN","hGrow","hFourth","hNext"]));
 same("generic copied delayed growing helper",gd.growing_fifth_pair.text,U.declarations(I.helper_origin).growing_fifth_pair.text);
 same("actual copied canonical join helper",ad.canonical_next_columns.text,U.declarations(I.canonical_helper_origin).canonical_next_columns.text);
 same("actual copied fork projection helper",ad.retained_fork_fourth.text,U.declarations(I.canonical_helper_origin).retained_fork_fourth.text);
 const foundationRequired={
 column_equation:"output q i + 10 * carry q (i + 1) = q i + carry q i",
 back_column_equation:"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
 next_column_overflow_interior:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)",
 carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
 backCarry_bounded:"backCarry q L i ≤ 1",
 output_bounded:"output q i ≤ 9"
 };
 const foundationHeaders={};
 for(const [n,result] of Object.entries(foundationRequired)){const s=signature(I.foundation,n);same("Foundation public equation "+n,s.result,result);foundationHeaders[n]=s.header;}
 for(const txt of [
 "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
 "def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)",
 "def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
 "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"
 ])has("Foundation definition "+txt.slice(0,30),I.foundation,txt);
 has("delayed output index identity",gd.growing_fifth_pair.body,"have hindex : N-5 = N-1-4 := by omega");
 has("delayed output interior both digits",gd.growing_fifth_pair.body,"simp only [Nat.add_sub_cancel, extended, if_pos h5, if_pos hmirror, backOutput, hindex]");
 for(const [name,value,type] of [["hLow4",4,"low"],["hBack4",4,"back"],["hLow5",5,"low"],["hBack5",5,"back"]]){
  const expected=type==="low"?
    "change output m "+value+" + 10 * carry m "+(value+1)+" = m "+value+" + carry m "+value+" at "+name:
    "change backOutput m N "+value+" + 10 * backCarry m N "+value+" = m "+value+" + backCarry m N "+(value+1)+" at "+name;
  has("literal numeral specialization "+name,gd[gn].body,expected);
 }
 for(const s of ["carry_bounded m N hm.2.2.1 4 (by omega)","carry_bounded m N hm.2.2.1 5 (by omega)","carry_bounded m N hm.2.2.1 6 hN","backCarry_bounded m N 4 hm.2.2.1","backCarry_bounded m N 5 hm.2.2.1","backCarry_bounded m N 6 hm.2.2.1","output_bounded m 4","output_bounded m 5","output_bounded m (N-1-4)","output_bounded m (N-1-5)"])
  has("actual bit/digit bounds "+s,gd[gn].body,s);
 has("delayed emission equals actual output12",gd[gn].body,"hNext.symm.trans (growing_fifth_pair m N hN hGrow)");
 const fourthRows=[];
 for(const m4 of [6,15]){
  const bit=m4===6?0:1;
  for(const incoming of [0,1]){
   const value=m4+incoming;
   check("fourth quotient M4="+m4+" incoming="+incoming,Math.floor(value/10)===bit && value-10*bit>=0 && value-10*bit<=9,{m4,incoming,quotient:bit,remainder:value-10*bit});
   fourthRows.push({m4,incoming,matched_low5_and_back4:bit,remainder:value-10*bit});
  }
 }
 // Coefficient certificate: low5 + back4 - emitted-sum, then substitute
 // M4=6+9*s and low5=back4=s.
 const vars=["o5","bo4","c6","b4","m5","c5","m4","b5","one"];
 const low=[1,0,10,0,-1,-1,0,0,0],back=[0,1,0,10,0,0,-1,-1,0],emit=[1,1,0,0,0,0,0,0,-12];
 const combined=low.map((x,i)=>x+back[i]-emit[i]);
 check("linear equation combination",JSON.stringify(combined)===JSON.stringify([0,0,10,10,-1,-1,-1,-1,12]),{variables:vars,low5:low,back4:back,actual_emission:emit,combined});
 const collapsed={c6:combined[2],m5:combined[4],b5:combined[7],s:combined[3]+combined[5]+9*combined[6],one:combined[8]+6*combined[6]};
 check("fourth substitution cancels matched first cut",JSON.stringify(collapsed)===JSON.stringify({c6:10,m5:-1,b5:-1,s:0,one:6}),collapsed);
 const binaryCases=[];
 for(const c6 of [0,1])for(const b5 of [0,1]){
  const m5=6+10*c6-b5,lo=m5-10*b5,hi=lo+1;
  const admissible=lo<=9&&hi>=0;
  if(c6!==b5)check("unequal next cut excluded "+c6+"/"+b5,!admissible,{c6,b5,m5,back_output5_range:[lo,hi]});
  else check("matched next cut retains complete alternative "+c6+"/"+b5,admissible&&m5===6+9*b5,{c6,b5,m5,back_output5_range:[lo,hi]});
  binaryCases.push({low6:c6,back5:b5,m5,back_output5_range:[lo,hi],survives:admissible});
 }
 check("two complete predecessor alternatives",JSON.stringify(binaryCases.filter(r=>r.survives).map(r=>[r.m5,r.low6,r.back5]))===JSON.stringify([[6,0,0],[15,1,1]]));
 check("generic imposes no back6 conclusion",!gs.result.includes("backCarry m N 6"));
 has("all three main generic claims use both fourth alternatives",gd[gn].body,"have hNextMatch : carry m 6 = backCarry m N 5 := by\n    rcases hFourth with hSix | hFifteen <;> omega");
 // Complete actual-domain and parent inverses.
 same("all24 original caller binders",as.binders,os.binders);
 same("all24 immediate-parent binders",as.binders,ps.binders);
 check("actual exact24 explicit names",JSON.stringify(U.args(ad[an].header,an))===JSON.stringify(["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
 const [retained,rawExtra]=split(as.result,"∧"); const newExtra=strip(rawExtra);
 same("entire f77 return retained",strip(retained),ps.result);
 const parentOriginal=project(ps.result,[1,1,1]);
 same("hCurrent.1.1.1 is accepted OlderForks",parentOriginal,os.result);
 same("retained original L lower bound",project(parentOriginal,[2,1]),"13 ≤ L");
 const parentExtra=project(ps.result,[2]);
 const exNode="∃ (j k : Nat → Nat) (J K : Nat),";
 const parentPrefix=parentExtra.slice(0,parentExtra.indexOf(exNode)),newPrefix=newExtra.slice(0,newExtra.indexOf(exNode));
 same("guarded extra shares exact prefix before SAME existential",newPrefix,parentPrefix);
 const priorJK=afterExistential(parentExtra.slice(parentExtra.indexOf(exNode)),exNode);
 const newJK=afterExistential(newExtra.slice(newExtra.indexOf(exNode)),exNode);
 const [newRetainedJK,newM]=split(newJK,"∧");
 same("entire SAME prior J/K result is first conjunct",strip(newRetainedJK),priorJK);
 const priorFields=fieldsN(priorJK,15),expectedFields=[
 "Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J = C","K = J",
 "wordPrefix (columnSum j J) 5 = [2,7,1,8,4]",
 "wordPrefix (columnSum k K) 5 = [1,3,10,13,11]",
 "carry (columnSum j J) J = 0","carry (columnSum k K) K = 0",
 "columnSum k K 5 = 12","carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0",
 "carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1"
 ];
 expectedFields.forEach((x,i)=>same("exact inherited J/K field "+(i+1),priorFields[i],x));
 const cases=split(priorFields[14],"∨");
 check("both prior F5 arms retained",cases.length===2&&cases[0].includes("columnSum f U 5 = 6")&&cases[1].includes("columnSum f U 5 = 15"));
 const mNode="∃ (m : Nat → Nat) (N : Nat),";
 const mBody=afterExistential(strip(newM),mNode),mFields=fieldsN(mBody,9);
 const expectedM=[
 "Canonical (orbit 196 (t-8)) m N","K = N+1","L = N+4","13 ≤ N","17 ≤ L",
 "wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources",
 "carry (columnSum m N) N = 1",
 "(∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i)"
 ];
 expectedM.forEach((x,i)=>same("new actual M field "+(i+1),mFields[i],strip(x)));
 same("entire generic7 result inside actual M record",mFields[8].replaceAll("columnSum m N","__ROW_M__").replaceAll("(__ROW_M__)","m").replaceAll("__ROW_M__","m"),gs.result);
 check("actual new result leaves M-back6 unassigned",!newExtra.includes("backCarry (columnSum m N) N 6"));
 check("no new public guard",!as.binders.includes("13 ≤ N")&&!as.binders.includes("columnSum d L 5 = 14"));
 const pub=ad[an].body;
 has("retains original same witnesses and hRows",pub,"refine ⟨hA14, hE9, j, k, J, K, hRows, ?_⟩");
 has("parent called with original24 actual arguments",pub,"t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
 has("entire hCurrent retained",pub,"refine ⟨hCurrent, ?_⟩");
 has("original older M unpack",pub,"obtain ⟨g0, m, G0, N, hg0, hm, _hf1, _hf2,\n      _hJ0Six, _hG0Six, hN9, _hJ0C, _hG0J0, hG0N, hLN,\n      _hCoupled, _hG0P, hMP, hmG, _hg0NG, _hj0NG, _hClocks⟩ := hOlder");
 has("canonical K identity at exact t-7",pub,"canonical_columns_agree\n        (orbit 196 (t-7)) k g0 K G0 hk hg0).1");
 has("actual K width from original older predecessor",pub,"have hKN : K = N+1 := hKG0.trans hG0N");
 has("exact M-to-SAME-K transport",pub,"canonical_next_columns (orbit 196 (t-8)) m k N K hm hkStep");
 has("exact K-to-SAME-J transport",pub,"canonical_next_columns (orbit 196 (t-7)) k j K J hk hjStep");
 has("time bound from accepted width API",pub,"DecimalWidthGrowth.numeric196_width_bounds t");
 has("SAME actual current width",pub,"(orbit 196 t) d z L Q hd hz).1");
 check("numeric time implication coefficient check",2*13-7===19);
 for(const t of ["rw [show t-8+1 = t-7 by omega]","rw [show t-7+1 = t-6 by omega]"])has("explicit canonical time identity "+t,pub,t);
 has("earlier H branch excluded only by exact prefix1",pub,"have hImpossible : (11 : Nat) = 14 :=\n      congrArg (fun w : Word => w[1]!) hPrefixes");
 has("whole generic7 application",pub,"OlderThirdGrowingSixth.growing_predecessor_of_twelve\n      (columnSum m N) N\n      (NormalizationBridge.canonical_admissible (orbit 196 (t-8)) m N hm)\n      (by omega) hmG hM4 hNext12");
 const forks=parseLiteral(I.fork_source,"forkSources");
 check("only accepted16 source fork projection",forks.length===16&&new Set(forks.map(r=>JSON.stringify(r))).size===16);
 forks.forEach((row,i)=>check("fork fourth projection "+i,row.length===5&&[6,15].includes(row[4]),{row,index4:row[4]}));
 has("fork projection applies exact retained M membership",pub,"(wordPrefix (columnSum m N) 5) hMP");
 has("actual input12 from SAME K",pub,"(hMK 5 (by omega)).trans hK12");
 // Width collision proof.
 const width=ad.j_sixth_width.body;
 let prefixCarry=0;const prefix=[2,7,1,8,4],carryRows=[0];
 for(const x of prefix){prefixCarry=Math.floor((x+prefixCarry)/10);carryRows.push(prefixCarry);}
 check("exact J prefix low4 low5 zero",carryRows[4]===0&&carryRows[5]===0,{prefix,carries:carryRows});
 for(const [j,cut,equation] of [[10,4,"hLow4"],[11,5,"hLow5"],[12,6,"hLow6"]]){
  check("back6 overlaps actual low at J="+j,j-6===cut,{J:j,back_index:j-6,low_index:cut});
  has("explicit back-index change J="+j,width,"change carry q "+cut+" = 1 at hBackAt");
  has("typed bit contradiction J="+j,width,"("+equation+".symm.trans hBackAt)");
 }
 has("generic J>=10 scope",ad.j_sixth_width.header,"(hJ : 10 ≤ J)");
 has("actual retained J carry bounds used",pub,"j_sixth_width (columnSum j J) J (by omega) hJP hJLow6 hJBack6");
 has("width N lower12 derived",pub,"have hN12 : 12 ≤ N := by omega");
 // Fixed center at N=12, K=J=13. No arbitrary-width obstruction.
 const fixed=ad.twelve_width_impossible;
 has("actual admissibility symmetry at12",fixed.body,"have hMSym : m 6 = m 5 := hm.2.2.2.1 6 (by decide)");
 has("typed overflow emission at exact12/6",fixed.body,"change nextColumns m 12 6 + 10 * (carry m 7 + carry m 7) =\n    m 6 + m 5 + carry m 6 + carry m 6 at hEmit");
 has("actual edge used before arithmetic",fixed.body,"rw [hMK6] at hEmit");
 const fixedRows=[];
 for(const [m5,c6] of [[6,0],[15,1]]){
  const m6=m5,c7=Math.floor((m6+c6)/10),k6=m6+m5+2*c6-20*c7;
  const kout=(k6+1)%10,j6=2*kout,j7=Math.floor((j6+0)/10);
  check("both M cases force same K6="+m5,k6===12,{m5,c6,c7,k6});
  check("fixed K13 center gives J6/J7="+m5,kout===3&&j6===6&&j7===0,{kout,j6,j7});
  fixedRows.push({N:12,K:13,J:13,m5,m6,lowM6:c6,lowM7:c7,k6,lowK6:1,outputK6:kout,j6,lowJ6:0,lowJ7:j7,required_backJ6:1});
 }
 check("M reflected sixth exact index",12-1-6===5);
 check("both M overflow carries exact seventh index",6+1===7&&12-6+1===7);
 check("K width13 center reflection exact",13-1-6===6);
 check("J width13 reflected6 is actual low7",13-6===7);
 for(const literal of [
 "have hKPair : nextColumns k 13 6 = output k 6 + output k 6 := by\n    simp only [nextColumns, hKNG, if_pos rfl, columnSum, reflected]",
 "change (k 6 + carry k 6) % 10 = 3",
 "change (j 6 + carry j 6) / 10 = 0",
 "have hJBackAt : carry j 7 = 1 := hJBack6",
 "exact (by decide : (0 : Nat) ≠ 1) (hJ7.symm.trans hJBackAt)"
 ])has("fixed boundary proof "+literal.slice(0,45),fixed.body,literal);
 for(const label of ["hmAt12","hmGrowAt12","hMK6","hkNGAt13","hKJ6","hJBackAt13"]){
  const re=new RegExp("have "+label+"[\\s\\S]*?(?=\\n        (?:have|exact)|$)"),m=re.exec(pub);
  check("actual specialized input "+label,!!m&&m[0].includes("simpa only [h"),{literal:m?.[0]});
 }
 has("exact fixed-width contradiction application",pub,"twelve_width_impossible\n          (columnSum m N) (columnSum k K) (columnSum j J)\n          hmAt12 hmGrowAt12 hmCases hMK6 hKLow6 hkNGAt13 hKJ6 hJLow6 hJBackAt13");
 has("derived final current width",pub,"have hL17 : 17 ≤ L := by omega");
 has("complete M result and whole generic point",pub,"exact ⟨m, N, hm, hKN, hLN, hN13, hL17, hMP, hmG, hMK, hPoint⟩");
 check("no bare unsupported proof macro",!/\bby_contra\b|\bsorry\b|\badmit\b/.test(g+a));
 check("no new axiom declarations",!/^axiom\s/m.test(g+a));
 for(const [label,s]of [["generic",g],["actual",a]]){
  has(label+" explicit lexical reflected-carry scope",s,"open DecimalDigits FoldedDecimal DecimalZeroGap");
  for(const setting of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has(label+" retained setting "+setting,s,setting);
 }
 return {generic_signature:gs,actual_signature:as,parent_signature:ps,prior_J_K_record:priorJK,new_M_record:mBody,generic_equations:foundationHeaders,fourth_cut_cases:fourthRows,analytic_next_cut_cases:binaryCases,linear_certificate:{variables:vars,low,back,emit,combined,collapsed},fixed_width12_cases:fixedRows,source_forks:forks};
}


return function reviewThirdGrowing(input){
 const checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error("Independent review failed: "+id);}
 const norm=s=>s.replace(/\s+/g,"");
 function same(id,a,b){check(id,a===b,{actual:U.pin(a),expected:U.pin(b)});}
 function pincheck(id,raw,pin){const found=U.pin(raw);check(id,["bytes","sha256","git_blob"].every(k=>found[k]===pin[k]),{actual:found,expected:pin});}
 const packet=JSON.parse(input.packet_raw);
 pincheck("complete current immutable packet",input.packet_raw,{bytes:1672125,sha256:"63cb184a2eb65006ae978aa7fbbab851a96218a4b244cefdd9ffbfa8b4f6c65c",git_blob:"15ad094d9d8b230fb43eeae0dd47b711e060b3ea"});
 const files=packet.files;
 check("current exact27 member paths",Object.keys(files).length===27);
 for(const [path,f]of Object.entries(files)){
  check("safe unique source member "+path,!path.startsWith("/")&&!path.split("/").includes(".."));
  pincheck("whole current member "+path,f.content,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 }
 const baseRaw=files["history/ORIGINAL_SOURCE_PACKET.json"].content;
 pincheck("complete prior frozen8fb retained",baseRaw,{bytes:801780,sha256:"789f462f3db4ba550e89fbe7c9e85c8fa2fdba5f0396a4716934d32507f3f0de",git_blob:"8fb22d04cc4a4dc341e9b3dd970d1645c427007f"});
 const base=JSON.parse(baseRaw),bf=base.files,I=JSON.parse(files["BUILD_INPUTS.json"].content),BI=JSON.parse(bf["BUILD_INPUTS.json"].content);
 check("original exact24 member paths",Object.keys(bf).length===24);
 for(const [path,f]of Object.entries(bf))pincheck("whole preserved original member "+path,f.content,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 const paths={
 generic_source:"generic/OlderThirdGrowingSixth.lean.txt",generic_audit:"generic/ImportedAudit.lean.txt",generic_metadata_raw:"generic/ENDPOINTS.json",
 actual_source:"actual/ActualElevenOlderThirdGrowingSixth.lean.txt",actual_audit:"actual/ImportedAudit.lean.txt",actual_metadata_raw:"actual/ENDPOINTS.json"
 };
 for(const path of [paths.generic_source,paths.generic_audit,paths.generic_metadata_raw,paths.actual_source])same("exact unchanged current "+path,files[path].content,bf[path].content);
 for(const path of Object.keys(files).filter(x=>x.startsWith("context/")))same("exact unchanged authority "+path,files[path].content,bf[path].content);
 pincheck("accepted Foundation exact body",I.foundation,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
 const contexts={
 parent_source:"context/Parent.lean.txt",parent_audit:"context/ParentImportedAudit.lean.txt",parent_peer:"context/ParentIndependentReview.json",
 accepted_original_source:"context/OlderForks.lean.txt",fork_source:"context/OldestFiveIncomingFork.lean.txt",
 helper_origin:"context/GrowingHelperOrigin.lean.txt",canonical_helper_origin:"context/CanonicalHelperOrigin.lean.txt"
 };
 for(const [key,path]of Object.entries(contexts)){same("complete replay context "+key,I[key],files[path].content);same("current versus original context "+key,I[key],BI[key]);}
 pincheck("genuine reused parent review",I.parent_peer,{bytes:48252,sha256:"0baf0b73aebbba9a036f1429e4445126f17b7b98e0f921bb9dfe2cc07dc8cb53",git_blob:"1d705940d49735d3dcaf54046d3460bda03e510b"});
 const parentReview=JSON.parse(I.parent_peer);
 check("reused parent186+20 PASS status",parentReview.status==="PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&parentReview.independent_checks===186&&parentReview.failed===0&&parentReview.findings_count===20);
 check("parent review binds exact source and audit",parentReview.source.git_blob===files["context/Parent.lean.txt"].git_blob&&parentReview.audit.git_blob===files["context/ParentImportedAudit.lean.txt"].git_blob);
 same("accepted source authority header",signature(I.accepted_original_source,"actual196_older_incoming_forks").header,I.accepted_original_binding.complete_source_header);
 check("accepted parent documentary FULL16 qualified as24",I.accepted_original_binding.argument_count===24&&I.accepted_original_binding.accepted_audit_argument_count===24&&I.accepted_original_binding.qualification.includes("24 explicit arguments"));
 check("accepted parent source identity exact",U.pin(I.accepted_original_source).sha256===I.accepted_original_record.source_sha256);
 check("accepted carrier fixed",I.accepted_original_record.carrier==="98c6166493cf90d3bf9b4cc801612fe01043f5fd");
 // Reproduce existing author programs only as separate DATA evidence.
 const authorReplay=[];
 for(const [label,fs,ins,n,findings]of [["original",bf,BI,154,20],["current",files,I,164,21]]){
  const built=(new Function(fs["build_source.js"].content)())(ins);
  for(const [key,path]of Object.entries(paths))same(label+" whole author construction "+key,built[key],fs[path].content);
  const result=(new Function(fs["check_source.js"].content)())(ins,built),raw=JSON.stringify(result,null,2)+"\n";
  same(label+" full author report reproduction",raw,fs["AUTHOR_CHECKS.json"].content);
  check(label+" author reported limits",result.passed===n&&result.failed===0&&result.findings_count===findings&&result.scope.native===0&&result.scope.host===0);
  authorReplay.push({kind:label,checks:n,findings,report:U.pin(raw),whole_report_exact:true});
 }
 const gs=files[paths.generic_source].content,ga=files[paths.generic_audit].content;
 const as=files[paths.actual_source].content,aa=files[paths.actual_audit].content;
 const genericName="growing_predecessor_of_twelve",actualName="actual196_older_third_growing_sixth";
 const gsig=signature(gs,genericName),asig=signature(as,actualName),gas=signature(ga,"",true),aas=signature(aa,"",true);
 same("generic imported audit entire public type",gas.type,gsig.type);
 same("generic imported audit complete caller binders",gas.binders,gsig.binders);
 same("actual imported audit complete original24 binders",aas.binders,asig.binders);
 const oldAudit=bf[paths.actual_audit].content,oldSpan="wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources";
 const forks=parseLiteral(I.fork_source,"forkSources"),newSpan="wordPrefix (columnSum m N) 5 ∈ "+JSON.stringify(forks);
 check("original fresh audit membership unique",oldAudit.split(oldSpan).length-1===1);
 check("current literal membership unique",aa.split(newSpan).length-1===1);
 same("exact one-span audit forward",aa,oldAudit.replace(oldSpan,newSpan));
 same("exact one-span audit inverse",oldAudit,aa.replace(newSpan,oldSpan));
 check("audit literal delta exactly207 UTF8 bytes",U.pin(aa).bytes-U.pin(oldAudit).bytes===207);
 check("current actual audit no named fork table remains",!aa.includes("OldestFiveIncomingFork.forkSources"));
 const repair=JSON.parse(files["AUDIT_REPAIR.json"].content);
 same("declared audit inverse old span",repair.exact_old_span,oldSpan);
 same("declared audit inverse new span",repair.exact_new_span,newSpan);
 check("audit repair source-only history honest",repair.native_failure===false&&repair.source_bodies_changed===false&&repair.source_public_types_changed===false&&repair.generic_audit_changed===false);
 const pAudit=signature(I.parent_audit,"",true),[oldPart,newPart]=split(aas.result,"∧"),newSourcePart=strip(split(asig.result,"∧")[1]);
 same("entire inherited expanded audit return retained",strip(oldPart),pAudit.result);
 same("new audit body exact literal expansion only",strip(newPart),newSourcePart.replace("OldestFiveIncomingFork.forkSources",JSON.stringify(forks)));
 const fullEndpoints=[];
 for(const [label,source,audit,name,sp,ap,mp,count]of [
  ["generic",gs,ga,genericName,paths.generic_source,paths.generic_audit,paths.generic_metadata_raw,7],
  ["actual",as,aa,actualName,paths.actual_source,paths.actual_audit,paths.actual_metadata_raw,24]
 ]){
  const metadata=JSON.parse(files[mp].content),sig=signature(source,name),endpoint=metadata.endpoints[0],decl=U.declarations(source)[name];
  check(label+" one complete public endpoint",metadata.full_endpoint_count===1&&metadata.endpoints.length===1&&metadata.public_argument_counts[0]===count);
  same(label+" metadata entire public header",endpoint.complete_public_header,sig.header);
  same(label+" metadata entire source type",endpoint.source_type,sig.type);
  check(label+" exact explicit argument list",JSON.stringify(endpoint.argument_names)===JSON.stringify(U.args(decl.header,name))&&endpoint.argument_count===count);
  pincheck(label+" metadata source pin",source,metadata.source);
  pincheck(label+" metadata audit pin",audit,metadata.audit);
  same(label+" complete literal example",endpoint.definition_expanded_imported_example,audit.slice(audit.indexOf("example"),audit.indexOf("\n#print")).trimEnd()+"\n");
  check(label+" exact imported theorem application",audit.includes(metadata.module+"."+name+" "+endpoint.argument_names.join(" ")+"\n"));
  check(label+" full axiom request",audit.includes("#print axioms "+metadata.module+"."+name));
  check(label+" source-only status",metadata.status==="SOURCE_ONLY_UNCOMPILED");
  fullEndpoints.push({module:metadata.module,name,fully_qualified_name:endpoint.fully_qualified_name,argument_count:count,argument_names:endpoint.argument_names,source:U.pin(source),audit:U.pin(audit),complete_public_header:sig.header,complete_source_type:sig.type,complete_literal_audit:audit});
 }
 const math=reviewMathematics({U,I,files},check);
 check("source scope unchanged and unexecuted",packet.scope.native===0&&packet.scope.host===0&&packet.scope.provider_original===0&&packet.scope.controller===0&&packet.scope.refs===0&&packet.scope.new_model_search===false);
 check("current source scope two full endpoints",packet.full_endpoint_count===2&&JSON.stringify(packet.public_argument_counts)===JSON.stringify([7,24]));
 const hh=input.reviewer_harness_history||[];
 check("reviewer-only history preserved",hh.length===1&&hh[0].error==="Error: entire generic7 result inside actual M record"&&hh[0].phase==="independent_math");
 const findings=[
 {topic:"Current source selection",finding:"Review binds audit-only successor15ad. Both Lean source bodies and generic audit remain exact8fb bytes; the original complete24-member packet is retained inside the successor."},
 {topic:"Audit correction",finding:"The only requested artifact correction expands the fresh M fork-table reference to all16 exact accepted rows. It adds207 UTF8 bytes to the actual audit, with exact forward and inverse. No native failure or source-proof change is claimed."},
 {topic:"Two complete public interfaces",finding:"Generic full1 has7 explicit inputs. Actual full1 retains the accepted OlderForks24 inputs and the entire separately reviewed f77 return; no new actual caller hypothesis."},
 {topic:"Reused parent authority",finding:"The genuine186-check/20-finding f77 source review is pinned and reused. Its original/source-only status is preserved; this review does not reinterpret it as native admission."},
 {topic:"Matched predecessor",finding:"Actual growth, M4 in{6,15}, and actual nextColumns at5 equal12 force lowM5=backM4 and the exact M5 alternatives6/15 with lowM6=backM5."},
 {topic:"Analytic proof certificate",finding:"The low5 and reflected4 equations combine with the delayed emission to M5+backM5=6+10lowM6. The two unequal binary choices contradict the actual reflected5 digit bound."},
 {topic:"No free inward carry",finding:"M-back6 is bounded in the generic proof but receives no assigned conclusion value and no new external premise. It is never identified with K's reflected carry."},
 {topic:"Exact helper reuse",finding:"The delayed growth identity and canonical transport/fork-projection helpers are byte-identical to their pinned source origins. No new predecessor or width census is substituted."},
 {topic:"Numeral normalization",finding:"Four generic column equations use explicit change statements at4/5/6. The fixed12 overflow equation explicitly normalizes both reflected indices to6/7; actual width rewrites are visible before the contradiction."},
 {topic:"SAME existing witnesses",finding:"The actual proof takes j/k/J/K from hCurrent.2 and returns that entire hRows unchanged before adjoining M. It does not reselect the previously returned witnesses."},
 {topic:"Original earlier ancestry",finding:"M is the original OlderForks canonical ancestor at t−8. Canonical agreement at t−7 identifies the original older width with the SAME already returned K width."},
 {topic:"Actual transition joins",finding:"The proof derives both M→K and K→J from canonical numeric steps, with explicit time arithmetic under t≥19. No pointwise relation is introduced as a new public hypothesis."},
 {topic:"Original prefix fork",finding:"Only index4 of the accepted16-row M fork is projected, giving6/15. Every row is retained in the source result and is now literal in the imported audit."},
 {topic:"First width restriction",finding:"J's retained prefix gives actual low4=low5=0, while f77 gives low6=0 and back6=1. J=10/11/12 identify the back6 index with low4/5/6 and are excluded."},
 {topic:"Fixed center obstruction",finding:"The remaining N=12 case has K=J=13 and actual M symmetry M6=M5. Both matched M alternatives emit K6=12; same-width K nongrowth at its center gives J6=6."},
 {topic:"Final carry contradiction",finding:"J6=6 and lowJ6=0 force lowJ7=0. At J=13 the retained backJ6=1 is exactly lowJ7=1. Thus N≥13 and L=N+4≥17 are derived, not assumed."},
 {topic:"Both inherited sixth rows",finding:"The F5=6 and F5=15 branches, including all J/H/G coefficients and reflected carries, remain literal inside the SAME existing J/K record."},
 {topic:"Conditional scope",finding:"All new actual consequences remain below conclusion-side r=6, current D5=14, and H-prefix[4,14,2,16,8]. Other retained alternatives are unchanged."},
 {topic:"Complete imported contract",finding:"Both full imported examples match all public binders and applications; the whole inherited expanded audit is exact and the sole new table is fully literal."},
 {topic:"Reproduction",finding:"Both original154+20 and corrected164+21 author reports and all six rendered source/audit/metadata outputs are independently reproduced byte-for-byte as DATA evidence."},
 {topic:"Reviewer-only harness history",finding:"One preliminary checker assertion removed parentheses from a function argument while comparing an instantiated result. The corrected assertion abstracts the exact columnSum function first; the failed checker and checks are retained. No payload change resulted."},
 {topic:"Verification limit",finding:"This is independent source/API/mathematics review using cloud JS only. No Lean compile, kernel replay, native audit, host execution, provider-original acquisition, or ref action occurred. Final native admission remains separate."}
 ];
 return {schema:"p196-third-growing-predecessor-independent-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"/root/verification_route",current_packet:U.pin(input.packet_raw),original_packet:U.pin(baseRaw),independent_checks:checks.length,passed:checks.length,failed:0,checks,findings_count:findings.length,findings,
 full_endpoint_table:fullEndpoints,source_authority:{foundation:U.pin(I.foundation),accepted_older_source:U.pin(I.accepted_original_source),accepted_carrier:I.accepted_original_record.carrier,accepted_full24_binding:U.pin(files["context/OlderForksBinding.json"].content),immediate_parent_source:U.pin(I.parent_source),immediate_parent_audit:U.pin(I.parent_audit),reused_independent_review:U.pin(I.parent_peer)},
 audit_delta:{original:U.pin(oldAudit),current:U.pin(aa),old_span:oldSpan,new_span:newSpan,forward_inverse_exact:true,source_changes:0,public_type_changes:0},
 mathematics:math,author_data_replays:authorReplay,reviewer_history:{entries:hh.length,program_pins:hh.map(h=>U.pin(h.code)),raw_checks_retained:true,payload_changes:0},
 scope:{new_modules:2,full_endpoints:2,public_arguments:[7,24],source_unchanged:true,audit_only_correction:true,new_actual_hypotheses:0,M_back6_assigned:false,native:0,host:0,provider_originals:0,refs:0,new_model_search:false}};
}
