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
return function reviewActualCurrentSeventh(I){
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

  const P=JSON.parse(I.packet),F=I.files,inventory=Object.fromEntries(P.files.map(x=>[x.name,x]));
  const S=F["ActualElevenOlderThirdGroupThreeCurrentSeventh.lean.txt"],A=F["ImportedAudit.lean.txt"];
  const PS=F["context/parent_M8.lean.txt"],PA=F["context/parent_M8.ImportedAudit.lean.txt"],FS=F["context/previous_F6.lean.txt"],FA=F["context/previous_F6.ImportedAudit.lean.txt"];
  const NS=F["context/new66.lean.txt"],NA=F["context/new66.ImportedAudit.lean.txt"],GS=F["context/new35.lean.txt"],GA=F["context/new35.ImportedAudit.lean.txt"];
  const C=F["context/Root66.lean.txt"],CA=F["context/Root66.ImportedAudit.lean.txt"],RS=F["context/Root24.lean.txt"],RA=F["context/Root24.ImportedAudit.lean.txt"];
  const inv=JSON.parse(F["WHOLE_PARENT_INVERSE.json"]),meta=JSON.parse(F["ENDPOINTS.json"]),prov=JSON.parse(F["SOURCE_PROVENANCE.json"]);
  equal("Frozen packet identity",U.pin(I.packet).git_blob,"e74dc5e22795e58c1abe07770085bab83a349df6");
  equal("Frozen source identity",U.pin(S).git_blob,"303eaf571b1e1b77d43416c8ff470e9959ecffad");
  equal("Frozen literal audit identity",U.pin(A).git_blob,"fa50f2cdc74c0ad73fd445f5c952af87c7d8b0e2");
  for(const [path,raw]of Object.entries(F)){const want=inventory[path];check("Selected genuine packet member "+path,!!want);const p=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])equal("Member "+path+" "+k,p[k],want[k]);}
  const f6=JSON.parse(I.actualF6_review),m8=JSON.parse(I.M8_review),n66=JSON.parse(I.new66_review),r24=JSON.parse(F["context/Root24_independent_91_16.json"]),late=JSON.parse(I.later_binding);
  equal("ActualF6 independent461 report pin",U.pin(I.actualF6_review).git_blob,"a7d945f5b2747e8c3312b2fbe57d2138051a3eaf");
  equal("ActualF6 checks",f6.passed,461);equal("ActualF6 findings",f6.findings.length,20);check("ActualF6 all checks pass",f6.checks.every(x=>x.pass));
  equal("ActualF6 exact source",f6.source.git_blob,U.pin(FS).git_blob);equal("ActualF6 exact audit",f6.audit.git_blob,U.pin(FA).git_blob);
  equal("M8 independent93 report pin",U.pin(I.M8_review).git_blob,"c54891e610394945ab2acadf0f134da923b2ea8d");
  equal("M8 checks",m8.passed,93);equal("M8 findings",m8.findings,18);check("M8 all checks pass",m8.checks.every(x=>x.pass));
  equal("M8 exact source",m8.source,U.pin(PS).git_blob);equal("M8 exact audit",m8.audit,U.pin(PA).git_blob);
  equal("New66 independent69 report pin",U.pin(I.new66_review).git_blob,"aff49538c911f007f80ca184759ed6dce9258664");
  equal("New66 checks",n66.passed,69);equal("New66 findings",n66.findings.length,15);check("New66 all checks pass",n66.checks.every(x=>x.pass));
  equal("New35 exact source",n66.source.git_blob,U.pin(GS).git_blob);equal("New35 exact audit",n66.audit.git_blob,U.pin(GA).git_blob);
  equal("New66 exact source",n66.consumer.git_blob,U.pin(NS).git_blob);equal("New66 exact audit",n66.consumer_audit.git_blob,U.pin(NA).git_blob);
  equal("Root24 independent91 report pin",U.pin(F["context/Root24_independent_91_16.json"]).git_blob,"90b9443e9f3056c52ac72174b11e649669628197");
  equal("Root24 checks",r24.checks,91);equal("Root24 findings",r24.findings_count,16);check("Root24 all checks pass",r24.results.every(x=>x.pass));
  equal("Root24 exact source",r24.subject.source.git_blob,U.pin(RS).git_blob);equal("Root24 exact audit",r24.subject.audit.git_blob,U.pin(RA).git_blob);

  for(const [label,raw]of [["source",C],["audit",CA]]){
    const row=f6.checks.find(x=>x.name==="Root66 "+label+" bound");
    check("Reviewed461 retains Root66 "+label+" binding",!!row&&row.pass);
    equal("Root66 exact old "+label+" reused",row.evidence.actual,U.pin(raw).git_blob);
  }
  equal("Later dependency binding genuine",U.pin(I.later_binding).git_blob,"de41d13fb31a977a15290232c6b5ba1537865eb3");
  equal("Later69 binds same report",late.independent_report.git_blob,U.pin(I.new66_review).git_blob);
  equal("Later69 keeps source exact",late.source.git_blob,U.pin(S).git_blob);equal("Later69 keeps audit exact",late.audit.git_blob,U.pin(A).git_blob);
  equal("Frozen M8 pending label preserved",P.parent.independent_pin_status,"No separate current M8 peer pin supplied at construction; no claim inferred.");
  equal("Frozen new66 pending label preserved",prov.qualification.new66_peer_status,"Author-checked/source-only; independent review pending at this construction freeze");
  equal("Frozen parent M8 pending label preserved",prov.qualification.parent_M8_peer_status,"Author-checked/source-only frozen packet; no separate completed peer pin supplied to this construction");
  const name="actual196_older_third_group3_current_seventh",pn="actual196_older_third_group3_eight_finite_frontier",fn="actual196_older_third_group3_f6_three_twelve";
  const ss=X.signature(S,name),aa=X.signature(A,"example",true),ps=X.signature(PS,pn),pa=X.signature(PA,"example",true),fs=X.signature(FS,fn);
  const ns=X.signature(NS,"residual_third_f6_three_twelve_next"),cs=X.signature(C,"residual_third_f6_three_twelve"),rs=X.signature(RS,"physical_forward_seventh_one_two"),ra=X.signature(RA,"example",true);
  const args=U.args(ss.header,name);
  equal("Original full24 arity",args.length,24);equal("All source binder bytes unchanged",ss.binders,ps.binders);equal("All literal binder bytes unchanged",aa.binders,pa.binders);
  equal("Source and literal domains identical",ss.binders,aa.binders);equal("New66 caller bytes unchanged",ns.binders,cs.binders);
  equal("Metadata complete public header",meta.endpoints[0].complete_public_header,ss.header);equal("Metadata complete literal audit",meta.endpoints[0].complete_literal_audit,aa.header);
  equal("Metadata argument list",json(meta.endpoints[0].arguments),json(args));
  equal("Parent93 whole public result binding",m8.whole_public_header.result,ps.result);equal("Parent93 whole literal result binding",m8.whole_literal_audit.result,pa.result);
  same("Parent93 complete public binder groups",m8.whole_public_header.groups.join(" "),ps.binders);same("Parent93 complete literal binder groups",m8.whole_literal_audit.groups.join(" "),pa.binders);
  const parent=X.split(ps.result,"∧"),parentA=X.split(pa.result,"∧"),cur=X.split(ss.result,"∧"),curA=X.split(aa.result,"∧");
  equal("Whole prior source result retained",X.strip(cur[0]),ps.result);equal("Whole prior literal result retained",X.strip(curA[0]),pa.result);
  equal("Inverse record whole source parent",inv.whole_source_parent,ps.result);equal("Inverse record whole literal parent",inv.whole_literal_parent,pa.result);
  equal("Inverse record old source tail",inv.old_source_tail,parent[1]);equal("Inverse record old literal tail",inv.old_literal_tail,parentA[1]);
  const pointMap={b:"(columnSum b B)",f:"(columnSum f U)",a:"(columnSum a V)",e:"(columnSum e W)",d:"(columnSum d L)",P:"U"};
  const pointApplied=X.subst(rs.result,pointMap),pointAuditApplied=X.subst(ra.result,pointMap);
  equal("Root24 full literal result matches source",rs.result,ra.result);
  equal("Current full Root24 result has exact substitution",inv.root24.complete_return_type,pointApplied);
  equal("Root24 map has exact SAME functions",json(inv.root24.argument_map),json(pointMap));
  const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    (columnSum f U 5 = 6 →\n                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧\n                    ("+pointApplied+"))";
  equal("Exact new current-seventh leaf",inv.added_current_leaf,extra);
  equal("Complete source-tail inverse",one(cur[1],extra,"","New source leaf"),parent[1]);
  equal("Complete literal-tail inverse",one(curA[1],extra,"","New literal leaf"),parentA[1]);
  contains("Entire prior finite frontier retained in source",cur[1],inv.retained_fifteen_leaf);
  contains("Entire prior finite frontier retained in literal audit",curA[1],inv.retained_fifteen_leaf);
  for(const t of ["∃ phaseCount : Nat","∀ phaseIndex : Nat","phaseIndex < phaseCount","8+2*phaseCount < T","8+2*phaseIndex+1"])contains("Finite history literal "+t,inv.retained_fifteen_leaf,t);
  equal("No new caller premise",inv.new_public_premises,0);
  equal("SAME witness list",json(inv.same_witnesses),json(["j","k","m","s","v","w","x"]));
  const dec=U.declarations(S),fdec=U.declarations(FS),pub=dec[name],body=pub.body;
  equal("One public endpoint only",Object.values(dec).filter(x=>x.kind==="theorem"&&!x.private).length,1);
  equal("Exactly six reused private helpers",Object.values(dec).filter(x=>x.kind==="theorem"&&x.private).length,6);
  for(const h of ["fourth_quadruple","fourth_x_last","same_canonical_next_columns","growing_emission_at","same_actual_adjacent_columns","growing_four_nine_to_fourteen_back"])equal("Exact reviewed helper "+h,dec[h].text,fdec[h].text);
  for(const line of PS.split("\n").filter(x=>x.startsWith("open ")||x.startsWith("set_option ")))contains("Inherited source scope "+line,S,line);
  for(const line of PA.split("\n").filter(x=>x.startsWith("open ")||x.startsWith("set_option ")))contains("Inherited audit scope "+line,A,line);
  contains("Full literal proof uses original24",A,"exact P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh."+name+"\n    "+args.join(" "));
  equal("Exact new imports",json(S.split("\n").filter(x=>x.startsWith("import "))),json(["import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier","import P196.Direct196Nongrowth.ResidualThirdThreeTwelveContinuation","import P196.Direct196Nongrowth.CurrentSixForwardSeventhOneTwo"]));
  check("No incomplete proof or extra axiom",!/\b(sorry|admit|sorryAx|native_decide|axiom)\b/.test(S.replace(/#print axioms[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));

  const projectionEvidence={};
  const fifthLiteral=X.project(pa.result,inv.projections.FIFTH.path);
  for(const[k,p]of Object.entries(inv.projections)){
    const old=f6.projections[k];
    equal("Prior461 projection type "+k,p.type,old.type);
    equal("Correctly shifted parent path "+k,json(p.path),json(p.parent==="FIFTH"?old.path:[1,...old.path]));
    const actual=X.project(p.parent==="FIFTH"?fifthLiteral:ps.result,p.path);
    same("Current retained projection "+k,actual,p.type);
    contains("Proof uses exact projection "+k,body,p.term);
    projectionEvidence[k]={path:p.path,type:actual,term:p.term,prior:old.path};
  }
  contains("Clock E growth taken from retained fourth entry",body,"have hAtThree := congrArg (fun z : List Nat => z[3]!) hClock\n    change carry (columnSum e W) W = 1 at hAtThree\n    exact hAtThree");
  const guardsExpected=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"];
  function parseTail(t,label){
    const guards=[];for(const wanted of guardsExpected){const q=X.split(t,"→");same(label+" retained guard "+wanted,q[0],wanted);guards.push(q[0]);t=q[1];}
    const a14=X.split(t,"∧"),e9=X.split(a14[1],"∧");
    same(label+" A5=14",a14[0],"columnSum a V 5 = 14");same(label+" E5=9",e9[0],"columnSum e W 5 = 9");
    const jk=ex(e9[1]),jkp=X.split(jk.body,"∧"),rows=chain(jkp[0]),me=ex(jkp[1]),mp=X.split(me.body,"∧"),mf=chain(mp[0]);
    equal(label+" SAME JK binders",jk.binders,"(j k : Nat → Nat) (J K : Nat)");
    equal(label+" SAME M binders",me.binders,"(m : Nat → Nat) (N : Nat)");
    let afterM=mp[1];const mFacts=[];
    for(let k=0;k<4;k++){const q=X.split(afterM,"∧");mFacts.push(q[0]);afterM=q[1];}
    const se=ex(afterM),sp=X.split(se.body,"∧"),ve=ex(sp[1]),vp=X.split(ve.body,"∧"),we=ex(vp[1]),wp=X.split(we.body,"∧"),ng=X.split(wp[1],"→"),xe=ex(ng[1]),xf=chain(xe.body);
    for(const [n,got,want]of [["S",se.binders,"(s : Nat → Nat) (P : Nat)"],["V",ve.binders,"(v : Nat → Nat) (R : Nat)"],["W",we.binders,"(w : Nat → Nat) (Q : Nat)"],["X",xe.binders,"(x : Nat → Nat) (T : Nat)"]])equal(label+" SAME "+n+" binders",got,want);
    same(label+" M1=11 remains guarded",ng[0],"columnSum m N 1 = 11");
    return{guards,A5:a14[0],E5:e9[0],rows,mf,mFacts,S:sp[0],V:vp[0],W:wp[0],X:xf};
  }
  const records=parseTail(parent[1],"Parent"),newRecords=parseTail(cur[1],"Current");
  for(const k of ["rows","mf","mFacts","S","V","W"])equal("Complete SAME current record "+k,json(newRecords[k]),json(records[k]));
  equal("JK original record unchanged",json(records.rows),json(f6.record_bindings.J_K));
  equal("M original record unchanged",json(records.mf),json(f6.record_bindings.M));
  for(const k of ["S","V","W"])equal("Previous461 whole "+k+" record",X.strip(records[k]),X.strip(f6.record_bindings[k]));
  equal("Parent X record count",records.X.length,16);equal("Current X record count",newRecords.X.length,17);
  for(let k=0;k<16;k++)equal("Current keeps original X field "+k,newRecords.X[k],records.X[k]);
  for(let k=0;k<15;k++)equal("First15 X fields reuse461 "+k,records.X[k],f6.record_bindings.X[k]);
  const addedArrow=X.split(newRecords.X[16],"→");
  same("New conclusion keeps original group guard",addedArrow[0],"wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14]");
  const addedPair=X.split(addedArrow[1],"∧");
  same("M3/12 restricted to F6",X.strip(addedPair[0]),"columnSum f U 5 = 6 → columnSum m N 6 = 3 ∨ columnSum m N 6 = 12");
  equal("Whole Root24 under same group guard",X.strip(addedPair[1]),pointApplied);
  for(const text of [
    "refine ⟨hCurrent, ?_⟩","intro hr6 hD5 hThird","intro hM11",
    "obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,",
    "refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,",
    "hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,",
    "refine ⟨x, T, hx, hT12, hXW, hPred, hSix, hFive, hPairs, hXGrow,",
    "hQT, hClocks, hNT, hLT, hForbidden, hSurvives,\n    hUniform, hExistingFifteen, ?_⟩",
    "intro hGroup"
  ])contains("Whole witness tuple "+text.slice(0,45),body,text);
  const oldStart="  have hAt := of_decide_eq_true\n",oldEnd="  exact hSixForward.2\n";
  const oldAt=FS.indexOf(oldStart),oldEndAt=FS.indexOf(oldEnd,oldAt);
  check("Original461 proof span present",oldAt>=0&&oldEndAt>oldAt);
  const oldSpan=FS.slice(oldAt,oldEndAt+oldEnd.length);
  const newStart="    have hAt := of_decide_eq_true\n",newEnd="    exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩\n";
  const newAt=S.indexOf(newStart),newEndAt=S.indexOf(newEnd,newAt);
  check("Current F6 proof span present",newAt>=0&&newEndAt>newAt);
  const newIndented=S.slice(newAt,newEndAt+newEnd.length);
  const newSpan=newIndented.split("\n").map(l=>l?l.slice(2):l).join("\n");
  equal("F6 original exact span pin",json(U.pin(oldSpan)),json(inv.f6_transport.old_span));
  equal("F6 current exact span pin",json(U.pin(newSpan)),json(inv.f6_transport.new_span));
  const edits=[
    {before:"ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve",after:"ResidualThirdThreeTwelveContinuation.residual_third_f6_three_twelve_next"},
    {before:"  exact hSixForward.2\n",after:"  exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩\n"}
  ];
  equal("Exactly two permitted F6 edits",json(inv.f6_transport.edits),json(edits));
  let rebuilt=oldSpan;for(const [k,e]of edits.entries())rebuilt=one(rebuilt,e.before,e.after,"Forward F6 edit "+k);
  equal("Full F6 forward reconstruction",rebuilt,newSpan);
  let reversed=newSpan;for(const [k,e]of edits.slice().reverse().entries())reversed=one(reversed,e.after,e.before,"Reverse F6 edit "+k);
  equal("Full F6 inverse to reviewed461",reversed,oldSpan);
  equal("Indent-only wrapper reconstruction",newSpan.split("\n").map(l=>l?"  "+l:l).join("\n"),newIndented);
  const newCallMarker="ResidualThirdThreeTwelveContinuation.residual_third_f6_three_twelve_next";
  equal("Exactly one new66 call",body.split(newCallMarker).length-1,1);
  const callAt=newSpan.indexOf(newCallMarker),callEnd=newSpan.indexOf("\n  exact ⟨hSixForward",callAt);
  const actual66=words(newSpan.slice(callAt+newCallMarker.length,callEnd).trim()),formal66=binders(ns.header,"residual_third_f6_three_twelve_next");
  equal("Actual supplier66 arity",actual66.length,66);equal("Formal supplier66 arity",formal66.length,66);
  for(let k=0;k<66;k++){equal("Unchanged66 actual argument "+(k+1),actual66[k],f6.common66_call[k].actual);equal("Unchanged66 formal "+(k+1),formal66[k].name,f6.common66_call[k].formal);}
  const result66=X.split(ns.result,"∧");
  equal("New66 retains complete Root66 result",X.strip(result66[0]),X.strip(cs.result));
  same("M3/12 from new66 .1.2",X.project(ns.result,[1,2]),"m 6=3 ∨ m 6=12");
  same("B6 from new66 .2.1.2.2.2.1",X.project(ns.result,[2,1,2,2,2,1]),"b 6=9");
  const actual66map=Object.fromEntries(formal66.filter(p=>p.type==="Nat"||p.type==="Nat → Nat").map(p=>[p.name,actual66[formal66.findIndex(x=>x.name===p.name)]]));
  const projected66={
    M6:X.subst(X.project(ns.result,[1,2]),actual66map),
    B6:X.subst(X.project(ns.result,[2,1,2,2,2,1]),actual66map)
  };
  same("Actual M3/12 same M",projected66.M6,"(columnSum m N) 6=3 ∨ (columnSum m N) 6=12");
  same("Actual B6 same B",projected66.B6,"(columnSum b B) 6=9");
  contains("F6 branch result has only derived carry",body,"have hSixBranch : columnSum f U 5 = 6 →\n      (columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧\n      columnSum b B 6 = 9 ∧ backCarry (columnSum b B) B 6 = 1 := by");
  contains("Original backB6 retained in projection",newSpan,"exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩");
  const alternatives=X.split(records.rows[14],"∨"),six=chain(alternatives[0]),fifteen=chain(alternatives[1]);
  same("F6 B5=2 projection",X.project(alternatives[0],[2,2,2,1]),"columnSum b B 5 = 2");
  same("F15 B5=7 projection",X.project(alternatives[1],[2,2,2,1]),"columnSum b B 5 = 7");
  same("F6 original backB6=1",six[6],"backCarry (columnSum b B) B 6 = 1");
  same("F15 original F5=15",fifteen[0],"columnSum f U 5 = 15");
  let f15Result=records.X[15];
  for(const wanted of ["wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14]","columnSum f U 5 = 15"]){const q=X.split(f15Result,"→");same("Retained finite F15 guard "+wanted,q[0],wanted);f15Result=q[1];}
  const cOutput=X.project(f15Result,[1,1,2,2,2,1]);
  same("Exact retained F15 C-output6 projection",cOutput,"nextColumns (columnSum c C) (N+1) 6=0");
  contains("F15 uses retained SAME finite witness",body,"(hExistingFifteen hGroup hFifteen.1).1.1.2.2.2.1");
  same("Actual K=N+1 projection",X.project(records.mf.join(" ∧ "),[2,1]),"K = N+1");
  same("Actual L=N+4 projection",X.project(records.mf.join(" ∧ "),[2,2,1]),"L = N+4");
  same("Actual N>=13 projection",X.project(records.mf.join(" ∧ "),[2,2,2,1]),"13 ≤ N");
  const outerStart=body.indexOf("\n  obtain ⟨_hj, _hk, hJCWidth"),outer=body.slice(outerStart);
  check("New point transport outer block found",outerStart>=0&&outer.trimEnd().endsWith("exact ⟨(fun hF6 => (hSixBranch hF6).1), hPoint⟩"));
  for(const t of [
    "have hKN : K = N+1 := hM.2.1","have hLN : L = N+4 := hM.2.2.1","have hN13 : 13 ≤ N := hM.2.2.2.1",
    "have hCN : C = N+1 := by omega","have hWU : W = U+2 := by omega",
    "have ht27 : 27 ≤ t := by omega"
  ])contains("Actual width/time requirement "+t,outer,t);
  const widthTransport={C:"N+1",B:"N+1",U:"N+1",V:"N+2",W:"N+3",L:"N+4"};
  const timeStart="  obtain ⟨z, D, hz, _hLower, hUpper⟩ :=\n    DecimalWidthGrowth.numeric196_width_bounds t",timeEnd="  have ht27 : 27 ≤ t := by omega";
  const sliceTime=s=>{const a=s.indexOf(timeStart),b=s.indexOf(timeEnd,a);return s.slice(a,b+timeEnd.length);};
  equal("Exact previously reviewed numeric-time block",sliceTime(outer),sliceTime(FS));
  equal("Previously proved t>=27 identity",f6.time_identity.derivation,"t-27 = 2*(N-13) + (t+7-2*L) + 2*(L-N-4)");
  contains("Outer Canonical D uses SAME actual hd",outer,"(DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d z L D hd hz).1");
  const edges=[
    ["hCBMap",5,"c","b","C","B","hc","hb"],["hBFMap",4,"b","f","B","U","hb","hf"],
    ["hFAMap",3,"f","a","U","V","hf","ha"],["hAEMap",2,"a","e","V","W","ha","he"],
    ["hEDMap",1,"e","d","W","L","he","hd"]
  ];
  for(const[n,q,d,v,l,w,hd,he]of edges){
    contains("Exact outer adjacent map "+d+"->"+v,outer,"have "+n+" := same_actual_adjacent_columns t "+q+" "+d+" "+v+" "+l+" "+w+"\n    (by omega) (by decide) "+hd+" "+he);
    check("Retained t>=27 meets actual offset "+q,1<=q&&q<=27);
    check("Adjacent edge reused by461 "+n,f6.canonical_edges.some(x=>x[0]===n&&x[1]===q&&x[2]===d&&x[3]===v));
  }

  const typed=[
    ["hbU","Admissible U (columnSum b B)","hUB","hbAdm"],
    ["haU","Admissible (U+1) (columnSum a V)","hVU","haAdm"],
    ["heU","Admissible (U+2) (columnSum e W)","hWU","heAdm"],
    ["hBZeroU","carry (columnSum b B) U = 0","hUB","hBZero"],
    ["hAGrowU","carry (columnSum a V) (U+1) = 1","hVU","hAGrow"],
    ["hEGrowU","carry (columnSum e W) (U+2) = 1","hWU","hEGrow"]
  ];
  for(const[n,t,w,h]of typed)contains("Outer exact actual width transport "+n,outer,"have "+n+" : "+t+" := by\n    simpa only ["+w+"] using "+h);
  for(const[n,q,d,w,h]of [["hbAdm",4,"b","B","hb"],["hfAdm",3,"f","U","hf"],["haAdm",2,"a","V","ha"],["heAdm",1,"e","W","he"]])contains("Actual canonical admissibility "+n,outer,"have "+n+" := NormalizationBridge.canonical_admissible\n    (orbit 196 (t-"+q+")) "+d+" "+w+" "+h);
  const map6=[
    ["hBF6","nextColumns (columnSum b B) U 6 = columnSum f U 6","hUB","hBFMap"],
    ["hAE6","nextColumns (columnSum a V) (U+1) 6 = columnSum e W 6","hVU","hAEMap"],
    ["hED6","nextColumns (columnSum e W) (U+2) 6 = columnSum d L 6","hWU","hEDMap"]
  ];
  for(const[n,t,w,h]of map6)contains("Actual pointwise sixth-column map "+n,outer,"have "+n+" : "+t+" := by\n    simpa only ["+w+"] using "+h+" 6 (by omega)");
  contains("Actual F->A sixth-column map",outer,"have hFA6 : nextColumns (columnSum f U) U 6 = columnSum a V 6 :=\n    hFAMap 6 (by omega)");
  contains("B5 bound splits only original two rows",outer,"have hB5 : columnSum b B 5 ≤ 8 := by\n    rcases hCases with hSix | hFifteen\n    · have hValue : columnSum b B 5 = 2 := hSix.2.2.2.1\n      omega\n    · have hValue : columnSum b B 5 = 7 := hFifteen.2.2.2.1\n      omega");
  check("Both inherited B5 coefficients imply bound",2<=8&&7<=8);
  contains("E4 derived from SAME fifth prefix and r6",outer,"have hEFour : columnSum e W 4 = 4 := by\n    have hAtFour := congrArg (fun z : List Nat => z[4]!) hEPrefix\n    change columnSum e W 4 = r-2 at hAtFour\n    simpa only [hr6] using hAtFour");
  equal("E4 exact numeral specialization",6-2,4);
  const branchType="(columnSum f U 5 = 15 ∧ columnSum b B 6 = 0) ∨\n      (columnSum f U 5 = 6 ∧ columnSum b B 6 = 9 ∧\n        backCarry (columnSum b B) U 6 = 1)";
  contains("Derived two-case branch has no new premise",outer,"have hBranch :\n      "+branchType+" := by");
  contains("F6 branch uses actual new66 and width-normalized backB",outer,"· have hSixFrame := hSixBranch hSix.1\n      have hBackU : backCarry (columnSum b B) U 6 = 1 := by\n        simpa only [hUB] using hSixFrame.2.2\n      exact Or.inr ⟨hSix.1, hSixFrame.2.1, hBackU⟩");
  contains("F15 parent C-output transported at exact width",outer,"· have hCOutput : nextColumns (columnSum c C) C 6 = 0 := by\n        simpa only [hCN] using\n          (hExistingFifteen hGroup hFifteen.1).1.1.2.2.2.1");
  contains("F15 C->B equality direction is correct",outer,"have hB6 : columnSum b B 6 = 0 :=\n        (hCBMap 6 (by omega)).symm.trans hCOutput\n      exact Or.inl ⟨hFifteen.1, hB6⟩");
  const pointName="physical_forward_seventh_one_two",pointMarker="CurrentSixForwardSeventhOneTwo."+pointName;
  equal("One complete reviewed point call",body.split(pointMarker).length-1,1);
  const pointAt=outer.indexOf(pointMarker),pointEnd=outer.indexOf("\n  exact ⟨",pointAt);
  const pointActual=words(outer.slice(pointAt+pointMarker.length,pointEnd).trim()),pointFormals=binders(rs.header,pointName);
  const expectedPointActual=["(columnSum b B)","(columnSum f U)","(columnSum a V)","(columnSum e W)","(columnSum d L)","U","hbU","hfAdm","haU","heU","(by omega)","hBZeroU","hFGrow","hAGrowU","hEGrowU","hBF6","hFA6","hAE6","hED6","hB5","hA14","hEFour","hE9","hBranch"];
  equal("Exact actual24 point arguments",json(pointActual),json(expectedPointActual));equal("Point formal arity",pointFormals.length,24);
  const pointExpectedTypes=[
    "Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat → Nat","Nat",
    "Admissible U (columnSum b B)","Admissible U (columnSum f U)",
    "Admissible (U+1) (columnSum a V)","Admissible (U+2) (columnSum e W)","6 < U",
    "carry (columnSum b B) U=0","carry (columnSum f U) U=1",
    "carry (columnSum a V) (U+1)=1","carry (columnSum e W) (U+2)=1",
    "nextColumns (columnSum b B) U 6=(columnSum f U) 6",
    "nextColumns (columnSum f U) U 6=(columnSum a V) 6",
    "nextColumns (columnSum a V) (U+1) 6=(columnSum e W) 6",
    "nextColumns (columnSum e W) (U+2) 6=(columnSum d L) 6",
    "(columnSum b B) 5≤8","(columnSum a V) 5=14","(columnSum e W) 4=4","(columnSum e W) 5=9",
    "((columnSum f U) 5=15 ∧ (columnSum b B) 6=0) ∨ ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1)"
  ];
  const pointCall=pointFormals.map((p,k)=>{const type=X.subst(p.type,pointMap);same("Point formal substitution "+(k+1),type,pointExpectedTypes[k]);return{position:k+1,formal:p.name,actual:pointActual[k],type};});
  contains("Final point returned whole on same tuple",outer,"exact ⟨(fun hF6 => (hSixBranch hF6).1), hPoint⟩");
  const pointFields=chain(pointApplied);
  equal("Whole point conjunction fields",pointFields.length,8);
  for(const[k,t]of [
    [0,"(columnSum e W) 6=11 ∨ (columnSum e W) 6=12"],
    [1,"(columnSum d L) 6=1 ∨ (columnSum d L) 6=2"],
    [2,"(columnSum e W) 6=(columnSum d L) 6+10"],
    [3,"carry (columnSum e W) 6=0"],[4,"carry (columnSum e W) 7=1"],
    [5,"backCarry (columnSum e W) (U+2) 5=1"],[6,"backCarry (columnSum e W) (U+2) 6=1"]
  ])same("Retained point result field "+k,pointFields[k],t);
  const pointArms=X.split(pointFields[7],"∨"),f15Arm=chain(pointArms[0]),f6Arm=chain(pointArms[1]);
  equal("Both exact point arms retained",pointArms.length,2);equal("F15 point all six fields",f15Arm.length,6);equal("F6 point all six fields",f6Arm.length,6);
  same("F15 point original case",f15Arm[0],"(columnSum f U) 5=15");
  same("F6 point original case",f6Arm[0],"(columnSum f U) 5=6");
  same("F15 B6=0 remains actual",f15Arm[1],"(columnSum b B) 6=0");
  same("F6 B6=9 remains actual",f6Arm[1],"(columnSum b B) 6=9");
  contains("F15 free future back carry retained",pointArms[0],"backCarry (columnSum b B) U 7");
  contains("F6 free reflected F carry retained",pointArms[1],"backCarry (columnSum f U) U 6");
  check("New leaf assigns no M-back carry",!/\bbackCarry \(columnSum m N\)/.test(extra));
  check("No quantified helper aliases in new literal leaf",!/\b(?:Root24|physical_forward_seventh_one_two|CurrentSeventhProfile|CurrentSixProfile)\b/.test(extra));
  const auditCall=A.slice(A.lastIndexOf("  exact ")).split("\n\n#print")[0];
  contains("Literal audit instantiates whole original domain",auditCall,args.join(" "));
  equal("Audit contains one imported example",(A.match(/^example\b/gm)||[]).length,1);
  equal("Audit prints only this endpoint axioms",(A.match(/^#print axioms /gm)||[]).length,1);
  contains("Audit explicit original24 theorem name",A,"#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh."+name);
  findings.push(
    "The frozen source303e and auditfa50 pass focused source/API/composition review without any source correction. No Lean or native execution is claimed.",
    "All original24 binder bytes are retained; the new current-seventh result is conclusion-side under the original r6, D5=14, H-third, M1=11 and group3 guards.",
    "The complete87cf parent is the first conjunction, including its finite M8 phase count, every earlier pair and both existing F15 terminal alternatives.",
    "All SAME j/k/m/s/v/w/x existential witnesses and their complete original records survive the exact source and literal-audit inverses.",
    "The new report separately binds the later genuine M8 independent93 and new35/66 independent69 evidence. Frozen author peer-pending labels remain unchanged as history.",
    "The exact prior actualF6 independent461 report is reused, including its original299/160/333 dependencies, rather than rerunning any old scalar or finite-certificate proof.",
    "Six private helper bodies are byte-identical to the reviewed actualF6 source. Canonical adjacency, E-back carry derivation and all old Foundation arithmetic are reused unchanged.",
    "The complete F6 proof span differs only by the new66 endpoint name and final result projections, plus two-space indentation. Forward and inverse reconstruction are exact.",
    "All66 actual supplier arguments and all66 formal names are unchanged from the reviewed old application. The new66 full caller bytes are identical.",
    "New66 projection .1.2 supplies SAME M6=3 or12; projection .2.1.2.2.2.1 supplies SAME B6=9. Original hFutureCuts supplies actual B-back6=1.",
    "F6 does not add a public E-back premise: the existing E4/E5, FifthHistory cuts and actual E->D5 proof block is literally retained.",
    "The outer point application reuses the accepted numeric-width block and derives t>=27, C=N+1, U=B and W=U+2 from the SAME original witnesses.",
    "Five adjacent canonical maps C->B->F->A->E->D use actual widths and offsets5..1. The same canonical transport helper was already reviewed in461.",
    "The Root24 point is called at U with exact admissibility, nongrowth/growth, four column6 maps, B5<=8, A5=14, E4=4 and E5=9. All24 formal substitutions are checked.",
    "The inherited F6 and F15 rows give B5=2 and7 respectively. Neither alternative is discarded to obtain the bound B5<=8.",
    "For F15, the retained common25 result yields nextColumns C at6=0; exact C=N+1 normalization and the SAME C->B map yield B6=0 in the correct equality direction.",
    "For F6, the derived B6=9 and original B-back6=1 instantiate the point's second branch. No F15 reflected carry is incorrectly reused.",
    "The complete Root24 result is appended: E6=11 or12, D6=1 or2, E6=D6+10, both E-low and E-back carries, and all two-mode correlations.",
    "The M3/12 consequence remains guarded by F5=6. The entire old F15 finite frontier remains independently available and is not weakened.",
    "The new literal audit is exactly the inherited fully expanded audit plus the explicit point result with SAME function substitution; no compact predicate hides a new conclusion.",
    "No value is assigned to the free M-back6 port by the new leaf. Future reflected B/F ports remain in their exact original point alternatives.",
    "This source-only verdict does not admit this module, its suppliers or any whole P196 claim; host/native/provider-original/ref/activation counts are zero."
  );
  const authorities={
    actualF6:{report:U.pin(I.actualF6_review),checks:461,findings:20,reused:true},
    M8:{report:U.pin(I.M8_review),checks:93,findings:18,reused:true,later_than_author_metadata:true},
    new35_66:{report:U.pin(I.new66_review),checks:69,findings:15,reused:true,later_binding:U.pin(I.later_binding)},
    Root24:{report:U.pin(F["context/Root24_independent_91_16.json"]),checks:91,findings:16,reused:true},
    inherited:f6.suppliers
  };
  return{
    schema:"p196-independent-actual-current-seventh-composition-review-v1",
    status:"PASS_SOURCE_API_COMPOSITION_ONLY_UNCOMPILED",
    reviewer:"verification_route",
    passed:checks.length,findings,checks,
    packet:U.pin(I.packet),module:"P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh",endpoint:name,full_endpoints:1,arguments:args,
    source:U.pin(S),audit:U.pin(A),complete_public_header:ss.header,complete_literal_audit:aa.header,
    parent_retention:{source:U.pin(PS),audit:U.pin(PA),source_first_conjunct_exact:true,audit_first_conjunct_exact:true,tail_inverse_exact:true,full_finite_leaf:U.pin(inv.retained_fifteen_leaf),unchanged_binders:ps.binders},
    dependency_authorities:authorities,
    projections:projectionEvidence,
    same_records:{JK:records.rows,M:records.mf,S:records.S,V:records.V,W:records.W,X_member_pins:records.X.map(U.pin)},
    f6_transport:{old_span:U.pin(oldSpan),new_unindented_span:U.pin(newSpan),new_indented_span:U.pin(newIndented),edits,all66_arguments:f6.common66_call,new_result_projections:projected66,old_E_bridge_reused:true},
    actual_time_width:{widths:widthTransport,time:f6.time_identity,canonical_edges:edges},
    F15_bridge:{parent_projection:[1,1,2,2,2,1],type:cOutput,width_rewrite:"C=N+1",map_direction:"nextColumns(C,C,6)=B6; symmetric map followed by retained output=0"},
    root24_call:pointCall,whole_point_result:pointApplied,
    source_reconstruction:{whole_parent:U.pin(ps.result),literal_parent:U.pin(pa.result),exact_added_leaf:extra,whole_retained_X_fields:16},
    qualification:{old_source_reviews_reexecuted:false,old_mathematics_reproved:false,native:0,host:0,provider_original:0,ref:0,activation:0,admission:false,source_or_audit_changed:false,historical_author_metadata_preserved:true},
    reviewer_preparation_history:I.review_history||null,
    reviewer_execution_correction:{record:{bytes:1313,sha256:"895520caa8216bcbde52fb1b531d4d8bc08fd5daa87d723e6cfe17f4431dfe19",git_blob:"1a37e3d3e1281de8b17c0b445772e0b5d2fd1c9e"},scope:"One reviewer-only arbitrary length assertion replaced by exact start/end checks; no source/audit edit."}
  };
};
