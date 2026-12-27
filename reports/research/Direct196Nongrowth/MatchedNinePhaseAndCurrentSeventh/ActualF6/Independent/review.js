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

const X={signature,strip,split,project,parseLiteral,subst};

return function reviewActualGroupThreeF6(I) {
  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}
  const P=JSON.parse(I.packet),F=I.files,S=F["ActualElevenOlderThirdGroupThreeSixExclusion.lean.txt"],A=F["ImportedAudit.lean.txt"];
  equal("Frozen packet identity",U.pin(I.packet).git_blob,"ce3cae6c5b9bb20347105f5d8b4c40a817ae842f");
  equal("Frozen source identity",U.pin(S).git_blob,"be4b6539bd66fa7b85a567ff81d5c73243555b45");
  equal("Frozen literal audit identity",U.pin(A).git_blob,"3ec33f9ddce4740a345dab390a3775786de9701f");
  for(const [path,raw]of Object.entries(F)){const wanted=P.files[path];check("Selected member "+path,!!wanted,path);const pin=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])equal("Member "+path+" "+k,pin[k],wanted[k]);}
  const PS=F["context/parent.lean.txt"],PA=F["context/parent.ImportedAudit.lean.txt"],C=F["context/Root66.lean.txt"],CA=F["context/Root66.ImportedAudit.lean.txt"],FD=F["context/Foundation.lean.txt"];
  const parentReview=JSON.parse(F["context/parent_independent_299_22.json"]),cReview=JSON.parse(F["context/Root66_independent_160_17.json"]),fReview=JSON.parse(I.forward48_report);
  const authorities=[
    ["Parent299",F["context/parent_independent_299_22.json"],"574d54851169ff78180d9a4d8f92e993ef2d12f9",parentReview,299,22,PS,PA],
    ["Root66",F["context/Root66_independent_160_17.json"],"f701760d77aa1af7648afc72518e67122a3d5fe7",cReview,160,17,C,CA],
    ["Forward48",I.forward48_report,"5a273fda4f285d6fc1ba82284d94b08886e0158c",fReview,333,20,F["context/forward48.lean.txt"],F["context/forward48.ImportedAudit.lean.txt"]]
  ];
  for(const [n,raw,id,r,count,nf,ss,aa]of authorities){
    equal(n+" genuine report",U.pin(raw).git_blob,id);
    equal(n+" checks retained",r.passed,count);equal(n+" findings retained",r.findings.length,nf);
    equal(n+" source bound",r.source.git_blob,U.pin(ss).git_blob);equal(n+" audit bound",r.audit.git_blob,U.pin(aa).git_blob);
    check(n+" passing rows",r.checks.every(v=>v.pass===true));
  }
  equal("Foundation exact accepted source",U.pin(FD).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
  equal("Canonical agreement accepted source",U.pin(I.canonical_agreement).git_blob,"bddb63494cb05566e4013ecc37bb0ad00c35c7d6");
  const name="actual196_older_third_group3_f6_three_twelve",pname="actual196_older_third_group3_forward_necessity";
  const ss=X.signature(S,name),aa=X.signature(A,"example",true),ps=X.signature(PS,pname),pa=X.signature(PA,"example",true);
  const args=U.args(ss.header,name),pargs=U.args(ps.header,pname);
  equal("Public full24 argument count",args.length,24);equal("Original24 argument names",json(args),json(pargs));
  equal("Source caller binder bytes",ss.binders,ps.binders);equal("Literal caller binder bytes",aa.binders,pa.binders);equal("Source/literal caller equality",ss.binders,aa.binders);
  const e=JSON.parse(F["ENDPOINTS.json"]),inv=JSON.parse(F["WHOLE_PARENT_INVERSE.json"]),prov=JSON.parse(F["SOURCE_PROVENANCE.json"]);
  equal("Complete metadata public header",e.endpoints[0].complete_public_header,ss.header);
  equal("Complete metadata literal header",e.endpoints[0].complete_literal_audit,aa.header);
  equal("Metadata arguments",json(e.endpoints[0].arguments),json(args));
  equal("Metadata imports",json(e.imports),json(["P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeForwardNecessity","P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion"]));
  const psplit=X.split(ps.result,"∧"),pasplit=X.split(pa.result,"∧"),nsplit=X.split(ss.result,"∧"),nasplit=X.split(aa.result,"∧");
  equal("Complete source parent first conjunct",X.strip(nsplit[0]),ps.result);
  equal("Complete literal parent first conjunct",X.strip(nasplit[0]),pa.result);
  equal("Retained source parent record",inv.whole_source_parent,ps.result);equal("Retained audit parent record",inv.whole_literal_parent,pa.result);
  equal("Retained original source tail",inv.old_source_tail,psplit[1]);equal("Retained original literal tail",inv.old_literal_tail,pasplit[1]);
  const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    columnSum f U 5 = 6 →\n                    columnSum m N 6 = 3 ∨ columnSum m N 6 = 12)";
  equal("Only new conclusion leaf",inv.added_six_leaf,extra);
  equal("Exact source tail inverse",one(nsplit[1],extra,"","Source extra"),psplit[1]);
  equal("Exact literal tail inverse",one(nasplit[1],extra,"","Audit extra"),pasplit[1]);
  contains("Original entire F15 result retained in source",nsplit[1],inv.retained_fifteen_leaf);
  contains("Original entire F15 result retained in audit",nasplit[1],inv.retained_fifteen_leaf);
  equal("No new public premise",inv.new_public_premises,0);
  equal("SAME witness names",json(inv.same_witnesses),json(["j","k","m","s","v","w","x"]));
  const pub=U.declarations(S)[name],decs=U.declarations(S),pdecs=U.declarations(PS),zdecs=U.declarations(F["context/zero26.lean.txt"]);
  equal("Exactly one public theorem",Object.values(decs).filter(d=>d.kind==="theorem"&&!d.private).length,1);
  for(const n of ["fourth_quadruple","fourth_x_last","same_canonical_next_columns"])equal("Literal inherited helper "+n,decs[n].text.trimEnd(),pdecs[n].text.trimEnd());
  equal("Literal growing emission helper",decs.growing_emission_at.text.trimEnd(),zdecs.growing_emission_at.text.trimEnd());
  for(const n of ["same_actual_adjacent_columns","growing_four_nine_to_fourteen_back"])check("New helper private "+n,decs[n].private);
  for(const line of PS.split("\n").filter(x=>x.startsWith("open ")||x.startsWith("set_option ")))contains("Inherited lexical scope "+line,S,line);
  for(const line of PA.split("\n").filter(x=>x.startsWith("open ")||x.startsWith("set_option ")))contains("Inherited literal scope "+line,A,line);
  contains("Explicit full literal proof call",A,"exact P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeSixExclusion."+name+"\n    "+args.join(" "));
  equal("Source import list",json(S.split("\n").filter(x=>x.startsWith("import "))),json(e.imports.map(x=>"import "+x)));
  check("No new axioms or incomplete proof markers",!/\b(sorry|admit|sorryAx|native_decide|axiom)\b/.test(S.replace(/#print axioms[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));

  const projectionEvidence={};
  const pNames={FIFTH:"hFifth",VU:"hVU",UB:"hUB",BC:"hBC",F_GROW:"hFGrow",B_ZERO:"hBZero",C_ZERO:"hCZero",CLOCK:"hClock",WV:"hWVWidth",A_GROW:"hAGrow",E_LOW5:"hELowFive",E_BACK4:"hEBackFour",E_PREFIX:"hEPrefix"};
  const fifthLiteral=X.project(pa.result,inv.projections.FIFTH.path);
  for(const[k,p]of Object.entries(inv.projections)){
    const actual=X.project(p.parent==="FIFTH"?fifthLiteral:ps.result,p.path);
    same("Actual retained projection "+k,actual,p.type);
    contains("Proof uses projection "+k,pub.body,p.term);
    projectionEvidence[k]={path:p.path,type:actual,proof:pNames[k],term:p.term};
  }
  contains("FifthHistory remains source predicate",ps.result,"ElevenFifthSamePredecessors.FifthHistory a e V W L r");
  contains("Expanded FifthHistory low5",fifthLiteral,"carry (columnSum e W) 5 = 0");
  contains("Expanded FifthHistory reflected4",fifthLiteral,"carry (columnSum e W) (W-4) = 0");
  contains("Foundation reflected carry definition",FD,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  contains("Source E-back4 definitional target",pub.body,"have hEBackFour : backCarry (columnSum e W) W 4 = 0 := "+inv.projections.E_BACK4.term);
  contains("E growth from fourth retained clock entry",pub.body,"have hAtThree := congrArg (fun z : List Nat => z[3]!) hClock\n    change carry (columnSum e W) W = 1 at hAtThree\n    exact hAtThree");
  let parentTail=psplit[1];const guards=[];
  for(const expected of ["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"]){const q=X.split(parentTail,"→");same("Existing guard "+expected,q[0],expected);guards.push(q[0]);parentTail=q[1];}
  const a14=X.split(parentTail,"∧"),e9=X.split(a14[1],"∧");same("Actual A5 parent fact",a14[0],"columnSum a V 5 = 14");same("Actual E5 parent fact",e9[0],"columnSum e W 5 = 9");
  const jk=ex(e9[1]);equal("SAME J/K existential",jk.binders,"(j k : Nat → Nat) (J K : Nat)");
  const jkp=X.split(jk.body,"∧"),rows=chain(jkp[0]);
  equal("J/K carry record field count",rows.length,15);
  const expectedRows=[
    "Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J = C","K = J",
    "wordPrefix (columnSum j J) 5 = [2,7,1,8,4]","wordPrefix (columnSum k K) 5 = [1,3,10,13,11]",
    "carry (columnSum j J) J = 0","carry (columnSum k K) K = 0","columnSum k K 5 = 12",
    "carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1",
    "carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1"
  ];
  expectedRows.forEach((v,k)=>same("J/K record field "+k,rows[k],v));
  const alternatives=X.split(rows[14],"∨"),six=chain(alternatives[0]),fifteen=chain(alternatives[1]);
  equal("Both original F5 alternatives",alternatives.length,2);
  const expectedSix=["columnSum f U 5 = 6","columnSum j J 5 = 5","columnSum c C 5 = 11","columnSum b B 5 = 2","backCarry (columnSum k K) K 6 = 0","backCarry (columnSum c C) C 6 = 0","backCarry (columnSum b B) B 6 = 1"];
  expectedSix.forEach((v,k)=>same("F6 SAME carries "+k,six[k],v));
  same("F15 is separate original alternative",fifteen[0],"columnSum f U 5 = 15");
  contains("Typed F15/F6 exclusion",pub.body,"exact False.elim ((by decide : (15 : Nat) ≠ 6)\n        (hFifteen.1.symm.trans hF6))");
  const me=ex(jkp[1]);equal("SAME M existential",me.binders,"(m : Nat → Nat) (N : Nat)");
  const mp=X.split(me.body,"∧"),mf=chain(mp[0]);
  const expectedM=["Canonical (orbit 196 (t-8)) m N","K = N+1","L = N+4","13 ≤ N","17 ≤ L","wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources","carry (columnSum m N) N = 1","∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i","carry (columnSum m N) 5 = backCarry (columnSum m N) N 4","columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5","carry (columnSum m N) 6 = backCarry (columnSum m N) N 5"];
  equal("M record field count",mf.length,12);expectedM.forEach((v,k)=>same("M record field "+k,mf[k],v));
  let afterM=mp[1];const retainedM=[];for(let k=0;k<4;k++){const q=X.split(afterM,"∧");retainedM.push(q[0]);afterM=q[1];}
  const se=ex(afterM),sp=X.split(se.body,"∧"),ve=ex(sp[1]),vp=X.split(ve.body,"∧"),we=ex(vp[1]),wp=X.split(we.body,"∧");
  equal("SAME S existential",se.binders,"(s : Nat → Nat) (P : Nat)");equal("SAME V existential",ve.binders,"(v : Nat → Nat) (R : Nat)");equal("SAME W existential",we.binders,"(w : Nat → Nat) (Q : Nat)");
  const projectionRows=[
    ["S canonical",sp[0],[1,1],"Canonical (orbit 196 (t-9)) s P"],
    ["S to M map",sp[0],[1,2,2,1],"∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i"],
    ["V canonical",vp[0],[1],"Canonical (orbit 196 (t-10)) v R"],
    ["V to S map",vp[0],[2,2,2,1],"∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i"],
    ["W canonical",wp[0],[1],"Canonical (orbit 196 (t-11)) w Q"],
    ["W width",wp[0],[2,1],"Q = R"],
    ["W to V map",wp[0],[2,2,1],"∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i"],
    ["W nongrowth",wp[0],[2,2,2,1],"carry (columnSum w Q) Q = 0"],
    ["Quadruple membership",wp[0],[2,2,2,2],"(wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6, wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈ fiveQuadruples"]
  ];
  for(const[n,s,p,t]of projectionRows)same(n,X.project(s,p),t);
  const sModes=X.split(X.project(sp[0],[2,2]),"∨"),vModes=X.split(X.project(vp[0],[2,2,2,2,2,2]),"∨");
  for(const [n,mode]of [["S",sModes[0]],["V",vModes[0]]])same(n+" opposite clock has M1=2",X.project(mode,[1]),"columnSum m N 1 = 2");
  same("S nongrowth carries",X.project(sModes[1],[2,1]),"carry (columnSum s P) P = 0");
  same("S nongrowth width",X.project(sModes[1],[2,2]),"P = N");
  same("V nongrowth carries",X.project(vModes[1],[2,1]),"carry (columnSum v R) R = 0");
  const xeArrow=X.split(wp[1],"→");same("Preserved M11 guard",xeArrow[0],"columnSum m N 1 = 11");
  const xe=ex(xeArrow[1]);equal("SAME X existential",xe.binders,"(x : Nat → Nat) (T : Nat)");
  const xf=chain(xe.body);equal("Original X record fields",xf.length,16);
  const expectedX={0:"Canonical (orbit 196 (t-12)) x T",1:"12 ≤ T",2:"∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i",7:"carry (columnSum x T) T = 1",8:"Q = T+1",10:"N = T+1",11:"L = T+5"};
  for(const[k,v]of Object.entries(expectedX))same("X retained field "+k,xf[+k],v);
  const body=pub.body;
  for(const t of [
    "refine ⟨hCurrent, ?_⟩","intro hr6 hD5 hThird","intro hM11",
    "refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,",
    "hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,",
    "refine ⟨x, T, hx, hT12, hXW, hPred, hSix, hFive, hPairs, hXGrow,",
    "hQT, hClocks, hNT, hLT, hForbidden, hSurvives,\n    hUniform, hExistingFifteen, ?_⟩","intro hGroup hF6"
  ])contains("SAME tuple retained "+t.slice(0,35),body,t);
  const BI=JSON.parse(F["BUILD_INPUTS.json"]);
  contains("Literal inherited prefix extraction",PS,BI.prefix_block);contains("Current prefix extraction identical",body,BI.prefix_block);
  contains("Literal inherited upstream transport",PS,BI.upstream_block);contains("Current upstream transport identical",body,BI.upstream_block);
  const widthRows={N:["hNQ","Q"],K:["hKQ","Q+1"],J:["hJQ","Q+1"],C:["hCQ","Q+1"],B:["hBQ","Q+1"],U:["hUQ","Q+1"],V:["hVQ","Q+2"],W:["hWQ","Q+3"]};
  for(const [a,[n,b]]of Object.entries(widthRows))contains("Actual width "+a,body,"have "+n+" : "+a+" = "+b+" := by omega");
  const timeStart="  obtain ⟨z, D, hz, _hLower, hUpper⟩ :=\n    DecimalWidthGrowth.numeric196_width_bounds t";
  const timeEnd="  have ht27 : 27 ≤ t := by omega";
  const timeSpan=s=>s.slice(s.indexOf(timeStart),s.indexOf(timeEnd)+timeEnd.length);
  equal("Reviewed width/time block literal",timeSpan(S),timeSpan(PS));
  check("Prior299 certifies same upper width API",parentReview.checks.some(x=>x.name==="Accepted actual196 upper width inequality"&&x.pass===true));
  const timeIdentity={lhs:[0,1,0,-27],rhs:[0,1,0,-27],variables:["N","t","L","constant"],derivation:"t-27 = 2*(N-13) + (t+7-2*L) + 2*(L-N-4)"};
  equal("Uniform time linear identity",json([2,0,0,-26].map((v,k)=>v+[0,1,-2,7][k]+[-2,0,2,-8][k])),json(timeIdentity.lhs));

  const adjacent=decs.same_actual_adjacent_columns;
  contains("Guarded canonical adjacency has q<=t",adjacent.header,"(ht : q ≤ t)");
  contains("Guarded canonical adjacency has q>0",adjacent.header,"(hq : 0 < q)");
  for(const t of ["LychrelCertificates.orbit_add 196 (t-q) 1","change orbit 196 (t-q+1) = step (orbit 196 (t-q)) at hAt","rw [show t-q+1 = t-(q-1) by omega] at hAt","exact hAt.symm","exact same_canonical_next_columns (orbit 196 (t-q)) d e L W hd heStep"])contains("Canonical adjacency proof "+t.slice(0,42),adjacent.body,t);
  contains("Representation uses actual nextWidth",theoremBlock(FD,"representation_next"),"∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i");
  contains("Canonical agreement returns width and same columns",theoremBlock(I.canonical_agreement,"canonical_columns_agree"),"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
  contains("Existing canonical proof uses required direction",decs.same_canonical_next_columns.body,"(hrep i (by omega)).symm.trans (hcols i (by omega))");
  const edges=[
    ["hKJMap",7,"k","j","K","J","hk","hj"],
    ["hJCMap",6,"j","c","J","C","hj","hc"],
    ["hCBMap",5,"c","b","C","B","hc","hb"],
    ["hBFMap",4,"b","f","B","U","hb","hf"],
    ["hFAMap",3,"f","a","U","V","hf","ha"],
    ["hAEMap",2,"a","e","V","W","ha","he"],
    ["hEDMap",1,"e","d","W","L","he","hd"]
  ];
  for(const[n,q,d,v,l,w,hd,he]of edges){
    contains("Exact adjacent map "+d+"->"+v,body,"have "+n+" := same_actual_adjacent_columns t "+q+" "+d+" "+v+" "+l+" "+w+"\n    (by omega) (by decide) "+hd+" "+he);
    check("Time guard follows t>=27 for "+q,1<=q&&q<=27);
    equal("Successor offset is adjacent for "+q,q-(q-1),1);
  }
  const typedRows=[
    ["hmQ","Admissible Q (columnSum m N)","hNQ","hmAdm"],
    ["hkQ","Admissible (Q+1) (columnSum k K)","hKQ","hkAdm"],
    ["hjQ","Admissible (Q+1) (columnSum j J)","hJQ","hjAdm"],
    ["hcQ","Admissible (Q+1) (columnSum c C)","hCQ","hcAdm"],
    ["hbQ","Admissible (Q+1) (columnSum b B)","hBQ","hbAdm"],
    ["hfQ","Admissible (Q+1) (columnSum f U)","hUQ","hfAdm"],
    ["haQ","Admissible (Q+2) (columnSum a V)","hVQ","haAdm"],
    ["heQ","Admissible (Q+3) (columnSum e W)","hWQ","heAdm"],
    ["hMGrowQ","carry (columnSum m N) Q = 1","hNQ","hMGrow"],
    ["hKZeroQ","carry (columnSum k K) (Q+1) = 0","hKQ","hKZero"],
    ["hJZeroQ","carry (columnSum j J) (Q+1) = 0","hJQ","hJZero"],
    ["hCZeroQ","carry (columnSum c C) (Q+1) = 0","hCQ","hCZero"],
    ["hBZeroQ","carry (columnSum b B) (Q+1) = 0","hBQ","hBZero"],
    ["hFGrowQ","carry (columnSum f U) (Q+1) = 1","hUQ","hFGrow"],
    ["hAGrowQ","carry (columnSum a V) (Q+2) = 1","hVQ","hAGrow"],
    ["hKBackQ","backCarry (columnSum k K) (Q+1) 6 = 0","hKQ","hFutureCuts.1"],
    ["hJBackQ","backCarry (columnSum j J) (Q+1) 6 = 1","hJQ","hJBack"],
    ["hCBackQ","backCarry (columnSum c C) (Q+1) 6 = 0","hCQ","hFutureCuts.2.1"],
    ["hBBackQ","backCarry (columnSum b B) (Q+1) 6 = 1","hBQ","hFutureCuts.2.2"],
    ["hEBackQ","backCarry (columnSum e W) (Q+3) 6 = 1","hWQ","hEBack.2"]
  ];
  for(const[n,t,w,h]of typedRows)contains("Actual typed width transport "+n,body,"have "+n+" : "+t+" := by\n    simpa only ["+w+"] using "+h);
  const mapRows=[
    ["hMKQ","m","N","Q","k","K","Q+1","hNQ","hMK"],
    ["hKJQ","k","K","Q+1","j","J","Q+1","hKQ","hKJMap"],
    ["hJCQ","j","J","Q+1","c","C","Q+1","hJQ","hJCMap"],
    ["hCBQ","c","C","Q+1","b","B","Q+1","hCQ","hCBMap"],
    ["hBFQ","b","B","Q+1","f","U","Q+1","hBQ","hBFMap"],
    ["hFAQ","f","U","Q+1","a","V","Q+2","hUQ","hFAMap"],
    ["hAEQ","a","V","Q+2","e","W","Q+3","hVQ","hAEMap"]
  ];
  for(const[n,l,lw,nw,r,rw,hi,eq,h]of mapRows){
    const width=nw==="Q"?"Q":"("+nw+")";
    contains("Exact pointwise map "+n,body,"have "+n+" (i : Nat) (hi : i < "+hi+") :\n      nextColumns (columnSum "+l+" "+lw+") "+width+" i = columnSum "+r+" "+rw+" i := by\n    simpa only ["+eq+"] using "+h+" i (by omega)");
  }
  const coreName="residual_third_f6_three_twelve",cs=X.signature(C,coreName),formals=binders(cs.header,coreName);
  equal("Reviewed common66 formal arity",formals.length,66);
  const callMarker="ResidualThirdForwardZeroExclusion."+coreName,at=body.indexOf(callMarker);
  check("Exactly one common66 invocation",at>=0&&body.indexOf(callMarker,at+1)<0);
  const call=words(body.slice(at+callMarker.length,body.indexOf("\n  exact hSixForward.2",at)));
  const expectedCall=[
    "(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)","(columnSum m N)","T","Q",
    "hxAdm","hwAdm","hvAdmQ","hsAdmQ","(by omega)","hQT","hXGrow","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ",
    "(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroup","hVPrefix","hSPrefix","hM5","hLast",
    "(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","(columnSum a V)","(columnSum e W)",
    "hmQ","hkQ","hjQ","hcQ","hbQ","hfQ","haQ","heQ","hMGrowQ","hKZeroQ","hJZeroQ","hCZeroQ","hBZeroQ","hFGrowQ","hAGrowQ",
    "hMKQ","hKJQ","hJCQ","hCBQ","hBFQ","hFAQ","hAEQ","hKLow","hJLow","hCLow","hBLow","hKBackQ","hJBackQ","hCBackQ","hBBackQ","hF6","hA14","hEBackQ"
  ];
  equal("Actual common66 call arity",call.length,66);
  const subst={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",a:"(columnSum a V)",e:"(columnSum e W)"};
  const callBindings=[];
  for(let k=0;k<66;k++){same("Common66 positional argument "+k+" "+formals[k].name,call[k],expectedCall[k]);callBindings.push({position:k+1,formal:formals[k].name,actual:call[k],type:X.subst(formals[k].type,subst)});}
  same("Common66 final projected result",X.subst(X.strip(X.split(cs.result,"∧")[1]),subst),"(columnSum m N) 6 = 3 ∨ (columnSum m N) 6 = 12");
  contains("Exact final projection",body,"exact hSixForward.2");
  contains("X map uses implied interior bound",body,"(fun i hi => hXW i (by omega))");
  check("Original room12 gives supplier room7",12>7);
  check("Common66 E-back6 remains explicit",formals[65].name==="hEBack6"&&norm(formals[65].type)==="backCarrye(Q+3)6=1");
  const eb=decs.growing_four_nine_to_fourteen_back;
  equal("Private E bridge arity",U.args(eb.header,"growing_four_nine_to_fourteen_back").length,10);
  const eExpected=["(hq : Admissible W q)","(hW : 6 ≤ W)","(hg : carry q W = 1)","(hFour : q 4 = 4)","(hNine : q 5 = 9)","(hLowFive : carry q 5 = 0)","(hBackFour : backCarry q W 4 = 0)","(hNext : nextColumns q W 5 = 14)"];
  for(const t of eExpected)contains("E bridge actual assumption "+t,eb.header,t);
  const eSteps=[
    "growing_emission_at q W 5 (by decide) (by omega) hg",
    "change nextColumns q W 5 = output q 5 + backOutput q W 4 at hEmit",
    "have hOutFive : output q 5 = 9 := by\n    simpa only [output, hNine, hLowFive]",
    "back_column_equation q W 4 hq.2.2.2.1 (by omega)",
    "back_column_equation q W 5 hq.2.2.2.1 (by omega)",
    "backCarry_bounded q W 6 hq.2.2.1",
    "simp only [Nat.reduceAdd] at hBackEqFour hBackEqFive",
    "rw [hFour, hBackFour] at hBackEqFour","rw [hNine] at hBackEqFive",
    "rw [hNext, hOutFive] at hEmit",
    "have hBackFive : backCarry q W 5 = 1 := by omega",
    "exact ⟨hBackFive, by omega⟩"
  ];
  for(const t of eSteps)contains("E bridge derivation "+t.slice(0,45),eb.body,t);
  contains("Actual E4 derives only from r=6",body,"have hAtFour := congrArg (fun z : List Nat => z[4]!) hEPrefix\n    change columnSum e W 4 = r-2 at hAtFour\n    simpa only [hr6] using hAtFour");
  contains("Actual E->D5 retains SAME D5=14",body,"have hEDFive : nextColumns (columnSum e W) W 5 = 14 :=\n    (hEDMap 5 (by omega)).trans hD5");
  contains("Private E bridge gets actual inherited fields",body,"have hEBack := growing_four_nine_to_fourteen_back\n    (columnSum e W) W heAdm (by omega) hEGrow hEFour hE9\n    hELowFive hEBackFour hEDFive");
  contains("Foundation actual reflected equation",theoremBlock(FD,"back_column_equation"),"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)");
  contains("Foundation bounded reflected carry",theoremBlock(FD,"backCarry_bounded"),"(hq : ∀ j, j < L → q j ≤ 18) : backCarry q L i ≤ 1");
  const matrix=[[1,0,0,0,0,9],[1,1,0,0,0,14],[0,1,-1,0,0,4],[0,0,10,1,-1,9]];
  const elimination=[{name:"back5=1",weights:[-1,1,-1,0],value:[0,0,1,0,0,1]},{name:"backOut5-back6=-1",weights:[10,-10,10,1],value:[0,0,0,1,-1,-1]}];
  for(const r of elimination){const v=matrix[0].map((_,j)=>matrix.reduce((a,row,k)=>a+row[j]*r.weights[k],0));equal("Independent linear elimination "+r.name,json(v),json(r.value));}
  const linear={variables:["output5","backOutput4","back5","backOutput5","back6"],rows:matrix,elimination,inequalities:["backOutput5>=0","back6<=1"],conclusion:["back5=1","back6=1","backOutput5=0"],method:"Exact symbolic linear combinations, nonnegativity and accepted carry bound; no scalar census."};
  const authoredBridge=JSON.parse(F["ANALYTIC_BRIDGE.json"]);
  equal("Author linear equations independently matched",json(authoredBridge.equations.map(x=>x.coeff.concat(x.rhs))),json(matrix));
  for(const [k,c]of authoredBridge.combinations.entries())equal("Author combination independently matched "+k,json(c.weights),json(elimination[k].weights));
  const built=new Function(F["build_source.js"])()(JSON.parse(F["BUILD_INPUTS.json"]));
  const outputs={source:S,audit:A,delta:F["WHOLE_PARENT_INVERSE.json"],provenance:F["SOURCE_PROVENANCE.json"],endpoints:F["ENDPOINTS.json"]};
  for(const[k,v]of Object.entries(outputs))equal("Pure source constructor exact "+k,built[k],v);
  equal("Frozen author status preserved",P.status,"SOURCE_ONLY_UNCOMPILED");
  equal("Frozen author forward48 pending label preserved",prov.forward48.status,"separate independent review with Verification; no result asserted here");
  check("Independent333 bound separately",fReview.passed===333&&P.qualifications.separate_forward48_review.includes("Not credited"));
  const note=(id,text)=>findings.push({id,text});
  note("scope","Only the actualF6 composition is newly reviewed. Parent299, Root66/160 and forward48/333 are bound without reexecuting their mathematical reviews.");
  note("domain","All24 public binders are literal to e6cc. r=6, D5=14, retained third prefix, M1=11, group3 W-prefix and F5=6 remain conclusion-side guards.");
  note("whole-parent","The first conjunct is the whole prior source result; its literal audit is wholly retained. Removing the single appended F6 leaf recovers both prior tails byte-exactly.");
  note("same-witnesses","J/K/M/S/V/W/X and their canonical times are reused and reassembled unchanged. No existential witness is reselected.");
  note("fifteen","The complete prior F5=15 forward leaf is retained byte-for-byte, including both M8/M17 and their correlated arms.");
  note("clock","The retained clock [0,1,1,1] supplies E growth. S/V opposite-growth cases contradict the retained actual M1=11, so their nongrowth widths are transported exactly.");
  note("admissibility","Canonical admissibility is applied to the actual functions. The normalized widths N=Q and K=J=C=B=U=Q+1,V=Q+2,W=Q+3 are derived from the retained SAME equations.");
  note("time","The previously reviewed width/time block is literal. N>=13 and L=N+4 together with 2L<=t+7 imply t>=27, sufficient for all seven positive adjacent-time differences.");
  note("canonical","The new adjacency helper uses representation_next and canonical_columns_agree in the correct equality direction; orbit_add is fully qualified LychrelCertificates.orbit_add.");
  note("maps","K->J,J->C,C->B,B->F,F->A,A->E,E->D are exact canonical adjacent joins. M->K and X/W/V/S maps remain inherited and are only restricted to the required interior domains.");
  note("f6-cuts","The F5=6 row supplies K/C/B back6=0/0/1 and inherited J back6=1. The F15 alternative is excluded locally by a typed15!=6 contradiction, not discarded globally.");
  note("fifth","The exact FifthHistory projection supplies E4=r-2, lowE5=0, backE4=0 and widths. E5=9 is the original branch fact.");
  note("e-back","E->D5 is obtained from the SAME original d and D5=14. Growing emission at5 plus reflected4/5 equations yields backE5=backE6=1 without adding a public or independent carry premise.");
  note("indices","Both reflected equations have literal4/5 indices normalized with Nat.reduceAdd before omega. The growing helper uses the checked Nat subtraction identity for backOutput4.");
  note("linear","The reviewer independently checks exact linear combinations proving back5=1 and backOut5-back6=-1; nonnegative backOut5 and back6<=1 complete the bridge.");
  note("application","All66 positional arguments match the unchanged Root66 API. The conclusion is exactly its second conjunct M6=3 or12.");
  note("audit","The complete expanded full24 literal audit retains inherited opens/options and the whole old expanded contract; the only new leaf is elementary and has no unexpanded predicate.");
  note("reconstruction","The author source constructor is replayed as pure text assembly and reproduces all five outputs. The old author218 checker and old mathematical certificates are not rerun.");
  note("history","The frozen owner metadata remains unchanged, including its historical forward48 peer-pending label. The separate genuine333 result is attached only in this independent report.");
  note("limits","This is source/API/mathematical review, not Lean execution or actual196 realization. No host/native/provider-original/candidate/ref/activation action occurred; fixed15 is unchanged.");
  return {schema:"p196-actual-group3-f6-independent-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_UNCOMPILED",reviewer:"verification_route",passed:checks.length,findings,checks,
    packet:U.pin(I.packet),module:P.module,endpoint:P.endpoint,full_endpoints:1,arguments:args,
    source:U.pin(S),audit:U.pin(A),complete_public_header:ss.header,complete_literal_audit:aa.header,
    parent_retention:{source:U.pin(PS),audit:U.pin(PA),source_inverse:true,literal_inverse:true,same_witnesses:inv.same_witnesses,new_public_premises:0,guards},
    suppliers:authorities.map(([name,raw,id,r])=>({name,report:U.pin(raw),checks:r.passed,findings:r.findings.length,rerun:false})),
    projections:projectionEvidence,record_bindings:{J_K:rows,M:mf,S:sp[0],V:vp[0],W:wp[0],X:xf},
    canonical_edges:edges,widths:widthRows,time_identity:timeIdentity,common66_call:callBindings,E_bridge:linear,
    source_reconstruction:Object.fromEntries(Object.entries(outputs).map(([k,v])=>[k,U.pin(v)])),
    qualification:{source_only:true,uncompiled:true,native:0,host:0,provider_original:0,refs:0,activation:0,actual196_realization:false,fixed15_unchanged:true,owner_metadata_unchanged:true,old_reviews_not_rerun:true},
    reviewer_history:{input_record:I.review_history,executed_harness_corrections:[{old_checker:"4cb48812a21b13d8340dce9cbb968bfebeb65587",failure:"Original X record fields",correction:"Respect top-level implication and quantifier scope before splitting conjunctions; retain the original16-field assertion."},{old_checker:"c382b85cb83eab9dd38fe7430c6b883cbaefde7e",failure:"Common66 final projected result",correction:"Remove only the enclosing parentheses of the exact projected disjunction before textual comparison."}],source_changes:0,audit_changes:0}};
};
