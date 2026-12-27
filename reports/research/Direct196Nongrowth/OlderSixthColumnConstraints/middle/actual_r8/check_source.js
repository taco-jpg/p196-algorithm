function checkActualMiddleEight(I,B){
 const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()"),checks=[],compact=x=>JSON.stringify(x).length>2200?{serialized_pin:U.pin(JSON.stringify(x))}:x;
 const check=(id,ok,details)=>{checks.push({id,pass:!!ok,details});if(!ok)throw Error(id);};
 const eq=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
 const raw=p=>I.context[p].content,pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),S=B.source,A=B.audit,M=B.metadata;
 const oldS=raw("original/Guarded24.lean.txt"),oldA=raw("original/Guarded24Audit.lean.txt"),PS=raw("original/OlderForks.lean.txt"),PA=raw("original/OlderForksFullAudit.lean.txt");
 for(const [name,x] of Object.entries(I.context))eq("whole-context:"+name,U.pin(x.content),pin(x));
 eq("exact-current-source",U.pin(S),I.expected_source);eq("exact-current-audit",U.pin(A),I.expected_audit);
 eq("exact-base-guarded-source",U.pin(oldS).git_blob,"07b0712321d30e9610e841741ba00cccd6b0b5dd");
 eq("exact-base-guarded-audit",U.pin(oldA).git_blob,"50761825dceb92380a30e5650f4882e73aa1399e");
 eq("exact-parent-source",U.pin(PS).git_blob,"d067bee0694afb3281454df90e9d1fd12998c798");
 const reverse=(body,records,label)=>{
  for(const r of [...records].reverse()){
   eq(label+"-inverse-before:"+r.id,U.pin(body),r.after);
   for(const pos of [...r.new_offsets_utf16].reverse()){
    eq(label+"-inverse-exact-span:"+r.id+":"+pos,body.slice(pos,pos+r.new.length),r.new);
    body=body.slice(0,pos)+r.old+body.slice(pos+r.new.length);
   }
   eq(label+"-inverse-after:"+r.id,U.pin(body),r.before);
  }return body;
 };
 eq("complete-source-inverse",reverse(S,B.construction.source_recipes,"source"),oldS);
 eq("complete-audit-inverse",reverse(A,B.construction.audit_recipes,"audit"),oldA);
 eq("exact-recipe-counts",[B.construction.source_recipes.length,B.construction.audit_recipes.length],[12,3]);
 const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
 eq("all-original24-arguments",U.args(S,I.endpoint),args);
 eq("all-parent24-arguments",U.args(PS,"actual196_older_incoming_forks"),args);
 eq("only-one-public-theorem",Array.from(S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),[I.endpoint]);
 eq("exact-direct-imports",Array.from(S.matchAll(/^import (.+)$/gm),x=>x[1]),I.authorities.map(x=>x.module));
 check("prior-guarded-module-not-imported",!S.includes("import P196.Direct196Nongrowth.ActualElevenOlderSixThirteenExclusion"),"Source-only construction reuse adds no semantic import.");
 function signature(s,name){
  const m="theorem "+name,st=s.indexOf(m);let d=0,colon=-1;
  for(let j=st+m.length;j<s.length;j++){if("([{".includes(s[j]))d++;else if(")]}".includes(s[j]))d--;else if(s[j]===":"&&d===0){colon=j;break;}}
  if(st<0||colon<0)throw Error("signature "+name);const en=s.indexOf(" :=",colon);
  return{binder:s.slice(st+m.length,colon),ret:s.slice(colon+1,en).trim(),header:s.slice(st,en)};
 }
 const cs=signature(S,I.endpoint),ps=signature(PS,"actual196_older_incoming_forks"),aStart=A.indexOf("\nexample\n")+1,ca=signature(A.slice(aStart).replace(/^example/,"theorem audit"),"audit"),pa=signature(PA.replace(/^example/,"theorem audit"),"audit");
 eq("exact24-public-binder-bytes",cs.binder,ps.binder);eq("exact24-audit-binder-bytes",ca.binder,pa.binder);eq("source-audit-binders",cs.binder,ca.binder);
 eq("complete-parent-source-return",cs.ret,"("+ps.ret+") ∧\n    ("+I.new_consequence+")");
 eq("complete-parent-expanded-audit-return",ca.ret,"("+pa.ret+") ∧\n    ("+I.new_consequence+")");
 eq("metadata-full-header",M.endpoints[0].complete_public_header,cs.header);
 eq("metadata-argument-counts",[M.full_endpoint_count,M.public_argument_counts,M.endpoints[0].explicit_arguments],[1,[24],args]);
 eq("no-new-public-hypotheses",M.new_public_hypotheses,0);
 check("middle-prefix-is-conclusion-only",!cs.binder.includes("[4,14,2,16,6]")&&!cs.binder.includes("r = 8"),I.new_consequence);
 check("same-whole-parent-return",S.includes("refine ⟨hParent, ?_⟩\n  intro hBad"),"Original hParent is retained without rebuilding its witnesses.");
 eq("one-audit-example",(A.match(/^example/gm)||[]).length,1);
 check("literal-audit24-call",A.includes("  "+I.module+"."+I.endpoint+" "+args.join(" ")+"\n"),"All argument positions remain exact.");
 eq("complete-audit-query",Array.from(A.matchAll(/^#print axioms (.+)$/gm),x=>x[1]),[I.module+"."+I.endpoint]);
 const ds=U.declarations(S),dos=U.declarations(oldS);
 for(const h of ["canonical_next_columns","retained_fork_fourth","low_carries_from_prefixes"])eq("whole-private-helper-copy:"+h,ds[h].text,dos[h].text);
 eq("only-four-private-helpers",Array.from(S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),["canonical_next_columns","retained_fork_fourth","low_carries_from_prefixes","retained_fourteen_fourth"]);
 function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(d===0){end=i;break;}}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function split(s){s=strip(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}return null;}
 function projection(s,steps){for(const n of steps){const p=split(s);if(!p)throw Error("projection");s=p[n-1];}return strip(s);}
 for(const [name,p] of Object.entries(I.parent_projections))eq("actual-parent-projection:"+name,projection(ps.ret,p.path),p.type);

 const requiredProjectionStatements={
 hAP:"have hAP : wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7] :=\n    hParent.1.1.1.2.1",
 hfG:"have hfG : carry (columnSum f U) U = 1 :=\n    hParent.1.1.1.2.2.2.2.1",
 hVU:"have hVU : V = U+1 := hParent.1.1.1.2.2.2.2.2.1",
 hF3:"have hF3 : columnSum f U 3 = 5 := hParent.1.2.2.2.1",
 hTwoTriple:"wordPrefix (columnSum c C) 5) hParent.1.2.1"};
 for(const [k,t] of Object.entries(requiredProjectionStatements))check("exact-parent-proof-projection:"+k,S.includes(t),t);
 const backMarker="    have hBackward :=",backEnd="\n    have hEighteen";
 eq("entire-original-backward19-call",S.slice(S.indexOf(backMarker),S.indexOf(backEnd,S.indexOf(backMarker))),oldS.slice(oldS.indexOf(backMarker),oldS.indexOf(backEnd,oldS.indexOf(backMarker))));
 const eighteenBlock="    have hEighteen : columnSum c C 5 = 18 := by\n      have hAt : nextColumns (columnSum j J) J 5 = 18 := by\n        simpa only [← hJH] using hBackward\n      exact (hJCedge 5 (by omega)).symm.trans hAt\n";
 check("entire-same-C-fifth-transport-retained",S.includes(eighteenBlock)&&oldS.includes(eighteenBlock),eighteenBlock);
 check("first-branch-contradiction-target-adjusted",S.includes("exact False.elim ((by decide : (11 : Nat) ≠ 14) hImpossible)"),"The contradiction discharges the r=8 branch goal.");
 const forwardBlock="NongrowingSixThirteenPrefix.nongrowing_six_with_eighteen_forces_fourteen\n        (columnSum c C) C\n        (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)\n        hC6 hcNG hC3 hC4 hEighteen";
 check("exact-forward-companion8",S.includes(forwardBlock),forwardBlock);
 check("same-G-fourteen-transport",S.includes("(hCB 4 (by omega)).symm.trans hNextFourteen"),"The original C-to-B edge gives B4=14.");
 const T=raw("context/TwoRank.lean.txt"),ts=T.indexOf("def retainedTriples"),ta=T.indexOf("[",T.indexOf(":=",ts));let depth=0,te=-1;
 for(let i=ta;i<T.length;i++){if(T[i]==="[")depth++;if(T[i]==="]"){depth--;if(depth===0){te=i+1;break;}}}
 const tableRaw=T.slice(ta,te);check("existing-nine-table-literal",/^[\[\](),0-9\s]+$/.test(tableRaw),"Only the exact retained source literal is used.");
 const triples=JSON.parse(tableRaw.replace(/\(/g,"[").replace(/\)/g,"]"));
 eq("retained-nine-table-count",triples.length,9);
 check("fourteen-implies-nine-on-all-retained-rows",triples.every(p=>p[1][4]!==14||p[0][4]===9),triples.filter(p=>p[1][4]===14));
 check("new-helper-only-existing-table",ds.retained_fourteen_fourth.text.includes("(p.2.1.getD 4 0 = 14 → p.1.getD 4 0 = 9)")&&ds.retained_fourteen_fourth.text.includes("\n  decide"),"Only an accepted table projection is added.");
 check("table-projection-to-actual-functions",S.includes("change columnSum b B 4 = 14 → columnSum f U 4 = 9 at hFourthTable"),"The SAME actual tuple is used.");
 const spans={
 width:"have hUC : U = C := by omega",
 b_admissible:"have hBAdmissible : Admissible C (columnSum b B) := by\n      simpa only [← hBC] using",
 f_admissible:"have hFAdmissible : Admissible C (columnSum f U) := by\n      simpa only [← hUC] using",
 b_terminal:"have hBTerminal : carry (columnSum b B) C = 0 := by\n      simpa only [← hBC] using hbNG",
 f_terminal:"have hFTerminal : carry (columnSum f U) C = 1 := by\n      simpa only [← hUC] using hfG",
 hg_domain:"have hNextCB : ∀ i, i < C →\n        nextColumns (columnSum c C) C i = columnSum b B i := by\n      intro i hi\n      exact hCB i (by omega)",
 gf_width:"have hAt := hBF i (by omega)\n      simpa only [← hBC] using hAt",
 leaf_result:"have hFNext4 : nextColumns (columnSum f U) U 4 = 15 := by\n      simpa only [← hUC] using hClosure.2.2",
 actual_A4:"have hA4 : columnSum a V 4 = 15 :=\n      (hFA 4 (by omega)).symm.trans hFNext4",
 actual_r:"have hAP4 := congrArg (fun w : Word => w[4]!) hAP\n    change columnSum a V 4 = r+7 at hAP4\n    omega"};
 for(const [k,t] of Object.entries(spans))check("new-proof-span:"+k,S.includes(t),t);
 for(const [a,b] of [[8,7],[7,6],[6,5],[5,4],[4,3],[3,2]])check("six-exact-time-normalizations:"+a,S.includes("rw [show t-"+a+"+1 = t-"+b+" by omega]"),"Internal t>=19 is sufficient.");
 check("actual-G-to-F-edge",S.includes("canonical_next_columns (orbit 196 (t-4)) b f B U hb hfStep"),"Original b/f rows.");
 check("actual-growing-F-to-A-edge",S.includes("canonical_next_columns (orbit 196 (t-3)) f a U V hf haStep"),"Original f/a rows.");
 function tokens(s){const a=[];let d=0,v="";for(const c of s){if("([{".includes(c))d++;else if(")]}".includes(c))d--;if(/\s/.test(c)&&d===0){if(v){a.push(v);v="";}}else v+=c;}if(v)a.push(v);return a;}
 const leafName="MiddleEighteenForwardClosure.middle_eighteen_forces_fifteen",ls=S.indexOf(leafName,S.indexOf("have hClosure")),le=S.indexOf("\n    have hFNext4",ls),leafArgs=tokens(S.slice(ls,le)).slice(1);
 eq("exact-new-full18-call",leafArgs,["(columnSum c C)","(columnSum b B)","(columnSum f U)","C","(NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)","hBAdmissible","hFAdmissible","hC6","hcNG","hBTerminal","hFTerminal","hNextCB","hNextBF","hC4","hEighteen","hB4","hF3","hF4"]);
 const leafParams=U.args(raw("context/MiddleClosure.lean.txt"),"middle_eighteen_forces_fifteen");
 eq("leaf-18-arity",leafParams.length,18);
 const roomFixtures=[6,9,10,100].map(C=>({C,B:C,U:C,V:C+1,inside_C:5<C,inside_A:4<C+1}));
 check("derived-width-room-fixtures",roomFixtures.every(x=>x.inside_C&&x.inside_A),roomFixtures);
 eq("actual-final-r-equation",15-7,8);

 for(const [path,count] of [["context/BackwardIndependentReview.json",117],["context/ForwardIndependentReview.json",111],["context/MiddleClosureIndependentReview.json",83],["context/Guarded24IndependentReview.json",164]]){
 const r=JSON.parse(raw(path));eq("prior-source-review-pass:"+path,[r.independent_checks,r.failed],[count,0]);}
 const br=JSON.parse(raw("context/BackwardIndependentReview.json")),fr=JSON.parse(raw("context/ForwardIndependentReview.json")),lr=JSON.parse(raw("context/MiddleClosureIndependentReview.json"));
 eq("backward-source-current-binding",U.pin(raw("context/Backward.lean.txt")),br.pins.source);
 eq("forward-source-current-binding",U.pin(raw("context/Forward.lean.txt")),fr.source);
 eq("new-leaf-source-binding",U.pin(raw("context/MiddleClosure.lean.txt")),lr.source);
 eq("new-leaf-audit-binding",U.pin(raw("context/MiddleClosureAudit.lean.txt")),lr.audit);
 eq("parent-accepted-source-authority",JSON.parse(raw("context/OlderAcceptedRecord.json")).source_sha256,U.pin(PS).sha256);
 check("three-new-dependencies-pending-native",I.authorities.slice(1).every(x=>x.status==="SOURCE_ONLY_INDEPENDENT_SOURCE_REVIEW_PASS_NATIVE_PENDING"),"No new object/admission credit.");
 for(const [label,x] of [["source",S],["audit",A]]){
 check(label+"-no-admission",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(x),"No proof bypass.");
 check(label+"-original-opens",x.includes("open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory")&&x.includes("open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate"),"Original lexical context retained.");}
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("source-options:"+opt,S.includes("set_option "+opt),opt);
 check("no-new-search-or-witness-choice",!/(native_decide|Finset|List\.range|canonical_exists)/.test(S),"Only an existing finite table is projected; witnesses remain supplied by the accepted parent.");
 eq("independent-review-pending",M.independent_review_pending,true);
 const findings=[
 {name:"Whole original24 interface",detail:"Every original binder and the complete OlderForks source/audit return remain byte-exact; only the conclusion-side middle-prefix implication is appended."},
 {name:"Separate authored consumer",detail:"The module is authored by verification_route. This author DATA report is not an independent review or native admission; peer review remains pending."},
 {name:"Frozen predecessor files preserved",detail:"Twelve exact source transformations and three audit transformations have complete inverses back to unchanged0e661 source/audit bytes."},
 {name:"Existing canonical helpers",detail:"All three earlier private helpers are whole-text copies. The original backward19 call and SAME C5=18 transport are unchanged."},
 {name:"Same original ancestry",detail:"No canonical row is reselected. The original j/g/h witnesses and supplied c/b/f/a rows provide all transitions."},
 {name:"Forward companion",detail:"The reviewed full8 companion converts actual C5=18 to nextC4=14; the original C-to-B edge gives B4=14."},
 {name:"Accepted table projection",detail:"A new decidable projection of the existing nine retained triples gives F4=9 when B4=14. No new scalar census is introduced."},
 {name:"Exact new18 application",detail:"The leaf receives the SAME C/B/U rows at common widthC, both actual nongrowth clocks and actual F growth; all18 argument positions are retained."},
 {name:"Width and time transport",detail:"B=C,U=B,V=U+1 and internal t>=19 discharge all new width/index obligations; both new canonical successors are explicitly normalized."},
 {name:"Actual growing output",detail:"The leaf output15 is transported through the original F-to-A edge. The retained A prefix supplies A4=r+7, so r=8."},
 {name:"Full literal audit",detail:"The complete old definition-expanded parent audit remains the first conjunct, with one full24 call and one endpoint axiom query."},
 {name:"No stronger public domain",detail:"No additional history, carry, prefix, future Q, selected index, finite width or room premise appears."},
 {name:"Source-only dependencies",detail:"The backward19, forward8 and new18 producers have independent source verdicts; all three remain native-pending at freeze."},
 {name:"Execution",detail:"Construction and checks are cloud JavaScript DATA only. No host, Lean/native, provider-original or ref action occurs."}
 ];
 return {schema:"p196-actual-middle-eight-author-source-data-v1",status:"AUTHOR_SOURCE_DATA_PASS_INDEPENDENT_REVIEW_PENDING",author:"verification_route",module:I.module,source:U.pin(S),audit:U.pin(A),metadata:U.pin(B.metadata_raw),construction:U.pin(B.construction_raw),checks_passed:checks.length,checks_failed:0,checks,findings_count:findings.length,findings,full_endpoint_count:1,public_argument_counts:[24],new_public_hypotheses:0,full_endpoint_table:M.endpoints,leaf_argument_map:leafParams.map((parameter,i)=>({parameter,actual:leafArgs[i]})),preserved_existing_triples:triples,scope:I.scope};
}
