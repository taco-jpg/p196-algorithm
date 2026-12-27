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
return function buildActualMatchedPhase(I){
  const checks=[],findings=[],json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,ok,evidence=null){if(!ok)throw Error(name);checks.push({name,pass:true,evidence});}
  function eq(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>250?U.pin(a):a,expected:typeof b==="string"&&b.length>250?U.pin(b):b});}
  function same(name,a,b){eq(name,norm(a),norm(b));}
  function contains(name,s,t){check(name,s.includes(t),t.length>250?U.pin(t):t);}
  function once(s,a,b,name){eq(name+" anchor count",s.split(a).length-1,1);return s.replace(a,b);}
  const F=I.files,PS=F["parent.lean.txt"],PA=F["parent.ImportedAudit.lean.txt"],GS=F["phase10.lean.txt"],GA=F["phase10.ImportedAudit.lean.txt"];
  const pr=JSON.parse(F["parent_independent_582_22.json"]),gr=JSON.parse(F["phase10_independent_134_17.json"]),oldInverse=JSON.parse(F["parent.WHOLE_PARENT_INVERSE.json"]);
  const expected={
    "parent.lean.txt":"303eaf571b1e1b77d43416c8ff470e9959ecffad",
    "parent.ImportedAudit.lean.txt":"fa50f2cdc74c0ad73fd445f5c952af87c7d8b0e2",
    "parent.SOURCE_PACKET.json":"e74dc5e22795e58c1abe07770085bab83a349df6",
    "parent.WHOLE_PARENT_INVERSE.json":"11cce79c5fb3d46f0b195d66f671f87bb3662809",
    "parent_independent_582_22.json":"933fadff9d5756fc263802060fae304b077cdae4",
    "phase10.lean.txt":"a6994329454f0f80011e8c0e8ad224d48f7bb483",
    "phase10.ImportedAudit.lean.txt":"3026e76a78c2516ed18f4e3713a74b4237409049",
    "phase10_independent_134_17.json":"62cc6021f87cbea6957ed3049010746d8645592b",
    "phase10_independent_REPRODUCTION.json":"766455d82d0e109011189496af8d7d6f2fd30111"
  };
  for(const[n,p]of Object.entries(expected))eq("Complete immutable input "+n,U.pin(F[n]).git_blob,p);
  eq("Whole literal proof template pin",U.pin(I.proof_template).git_blob,"d32da42fa0b6919d9579a3440e39858cd02a6b83");
  eq("Parent582 report count",pr.passed,582);eq("Parent582 findings",pr.findings.length,22);check("Parent582 rows pass",pr.checks.every(c=>c.pass));
  eq("Supplier134 report count",gr.passed,134);eq("Supplier134 findings",gr.findings.length,17);check("Supplier134 rows pass",gr.checks.every(c=>c.passed));
  eq("Parent source bound",pr.source.git_blob,U.pin(PS).git_blob);eq("Parent audit bound",pr.audit.git_blob,U.pin(PA).git_blob);
  eq("Supplier source bound",gr.source.git_blob,U.pin(GS).git_blob);eq("Supplier audit bound",gr.audit.git_blob,U.pin(GA).git_blob);
  const parentName="actual196_older_third_group3_current_seventh",genericName="physical_three_twelve_first_non_nine";
  const name="actual196_older_third_group3_matched_nine_phase",module="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNinePhase";
  const genericModule="P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase";
  const ps=X.signature(PS,parentName),pa=X.signature(PA,"example",true),gs=X.signature(GS,genericName),ga=X.signature(GA,"example",true);
  const args=U.args(ps.header,parentName),genericArgs=U.args(gs.header,genericName);
  eq("Same original24 domain",args.length,24);eq("Reviewed phase10 domain",genericArgs.length,10);
  eq("Parent report complete public type",pr.complete_public_header,ps.header);eq("Parent report complete audit",pr.complete_literal_audit,pa.header);
  eq("Phase peer complete public type",gr.complete_public_header,gs.header);eq("Phase peer complete literal audit",gr.complete_literal_audit,ga.header);
  eq("Generic full source/audit result",gs.result,ga.result);
  const alpha={m:"(columnSum m N)",k:"(columnSum k K)",N:"N",j:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf",phaseBase:genericModule+".phaseBase"};
  for(const n of ["matchedStop","matchedColumn","matchedCount","matchedHalf"])check("Fresh phase binder "+n,!new RegExp("\\b"+n+"\\b").test(ps.result));
  const phase=X.subst(gs.result,alpha);
  const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    columnSum f U 5 = 6 →\n                    ("+phase+"))";
  const pTail=X.split(ps.result,"∧")[1],aTail=X.split(pa.result,"∧")[1],anchor=oldInverse.added_current_leaf;
  const newTail=once(pTail,anchor,anchor+extra,"Source conclusion addition"),newAuditTail=once(aTail,anchor,anchor+extra,"Audit conclusion addition");
  const scopes=PS.split("\n").filter(l=>l.startsWith("open ")||l.startsWith("set_option ")).join("\n");
  const auditScopes=PA.split("\n").filter(l=>l.startsWith("open ")||l.startsWith("set_option ")).join("\n");
  const imports=["P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh",genericModule];
  const banner="/-!\nSOURCE_ONLY_UNCOMPILED. Author construction; independent review pending.\nThe complete current-seventh full24 parent and both F5 cases remain intact.\nOnly its existing group3/F5=6 branch receives the reviewed finite first\nnon-nine K column and matched3/6 M history, on the SAME M/K witnesses.\nThe generic phase10 proof is reused unchanged. No branch exclusion,\nendless-nine claim, new caller premise, or native admission is asserted.\n-/\n";
  const source=imports.map(x=>"import "+x).join("\n")+"\n\n"+banner+"namespace "+module+"\n"+scopes+"\n\n"+
    "theorem "+name+ps.binders+":\n    ("+ps.result+") ∧\n    "+newTail+" :="+I.proof_template+
    "\n#print axioms "+name+"\nend "+module+"\n";
  const audit="import "+module+"\n"+auditScopes+"\n\n"+
    "#check @"+module+"."+name+"\n#print "+module+"."+name+"\n#print axioms "+module+"."+name+"\n"+
    "#print "+genericModule+".phaseBase\n\n"+
    "example"+pa.binders+":\n    ("+pa.result+") ∧\n    "+newAuditTail+" := by\n  exact "+module+"."+name+"\n    "+args.join(" ")+"\n";
  const ss=X.signature(source,name),aa=X.signature(audit,"example",true);
  eq("Constructed original24 caller bytes",ss.binders,ps.binders);eq("Constructed original24 literal bytes",aa.binders,pa.binders);
  eq("Public and literal caller agree",ss.binders,aa.binders);eq("Constructed arity24",U.args(ss.header,name).length,24);
  const sspl=X.split(ss.result,"∧"),aspl=X.split(aa.result,"∧");
  eq("Whole source parent retained",X.strip(sspl[0]),ps.result);eq("Whole literal parent retained",X.strip(aspl[0]),pa.result);
  eq("Exact source-tail inverse",once(sspl[1],extra,"","Source inverse"),pTail);
  eq("Exact audit-tail inverse",once(aspl[1],extra,"","Audit inverse"),aTail);
  contains("Complete old F15 finite leaf preserved",sspl[1],oldInverse.retained_fifteen_leaf);
  contains("Whole old current-seventh leaf preserved",sspl[1],anchor);
  contains("Whole E/D current correlation retained",ss.result,"(columnSum e W) 6=(columnSum d L) 6+10");
  const body=U.declarations(source)[name].body;
  for(const s of ["refine ⟨hCurrent, ?_⟩","intro hr6 hD5 hThird","intro hM11","intro hGroup hF6",
    "hUniform, hExistingFifteen, hSeventh, ?_⟩","(hSeventh hGroup).1 hF6"])contains("SAME witness composition "+s,body,s);
  const rk=pr.same_records.JK,rm=pr.same_records.M;
  same("Exact K canonical provider",rk[1],"Canonical (orbit 196 (t-7)) k K");
  same("Exact K5 inherited",rk[8],"columnSum k K 5 = 12");
  same("Exact M canonical provider",rm[0],"Canonical (orbit 196 (t-8)) m N");
  same("Same K width",rm[1],"K = N+1");
  same("Existing N lower bound",rm[3],"13 ≤ N");
  same("Actual M growth",rm[6],"carry (columnSum m N) N = 1");
  same("Actual M->K complete map",rm[7],"∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i");
  contains("No canonical witness rechoice M",body,"(orbit 196 (t-8)) m N hm");
  contains("No canonical witness rechoice K",body,"(orbit 196 (t-7)) k K hk");
  contains("K width normalized exactly",body,"have hkN : Admissible (N+1) (columnSum k K) := by\n    simpa only [hKN] using hkAdm");
  contains("M->K point map domain exact",body,"have hMKAt (i : Nat) (hi : i < N+1) :\n      nextColumns (columnSum m N) N i = columnSum k K i :=\n    hMK i (by omega)");
  const callArgs=["(columnSum m N)","(columnSum k K)","N","hmAdm","hkN","hN13","hMGrow","hMKAt","hK5","hM6"];
  eq("Public generic parameter order",json(genericArgs),json(["m","k","N","hm","hk","hRoom","hGrow","hMK","hK5","hM6"]));
  contains("Exact phase10 application",body,"ResidualThirdMatchedNinePhase."+genericName+"\n    "+callArgs.join(" "));
  eq("Phase supplier used once",body.split("ResidualThirdMatchedNinePhase."+genericName).length-1,1);
  eq("No new private or public proof helper",Object.keys(U.declarations(source)).length,1);
  for(const s of ["7≤matchedStop","matchedStop≤N-5","(columnSum k K) matchedStop≠9","matchedColumn<matchedStop","7+matchedCount≤matchedStop","backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)","N=2*matchedHalf → matchedStop≤matchedHalf"])contains("Complete finite phase result "+s,phase,s);
  contains("F6 remains conclusion-side guard",extra,"columnSum f U 5 = 6 →");
  check("No extra public low/back/room premise",!/\b(?:hNewRoom|hPhase|hCut|hFuture)\b/.test(ss.binders));
  check("No new incomplete or native tactic",!/\b(sorry|admit|sorryAx|native_decide|axiom)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/#print axioms[^\n]*/g,"")));
  eq("Audit source phase statement same",X.subst(ga.result,alpha),phase);
  eq("One full literal example",(audit.match(/^example\b/gm)||[]).length,1);
  const phaseStart=GS.indexOf("def phaseBase : Nat → Nat\n"),phaseEnd=GS.indexOf("\n\nprivate theorem phaseBase_cases",phaseStart);
  check("Exact phaseBase definition available",phaseStart>=0&&phaseEnd>phaseStart);
  const phaseBase={text:GS.slice(phaseStart,phaseEnd)+"\n"};
  contains("Computed phase function is public and printed",audit,"#print "+genericModule+".phaseBase");
  const metadata={schema:"p196-actual-matched-nine-phase-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED_AUTHOR_CHECKED_INDEPENDENT_PENDING",module,imports,full_endpoints:1,endpoints:[{name,fully_qualified_name:module+"."+name,argument_count:24,arguments:args,complete_public_header:ss.header,complete_literal_audit:aa.header}],source:U.pin(source),audit:U.pin(audit),named_computational_definition:{name:genericModule+".phaseBase",complete_definition:phaseBase.text,source:U.pin(GS),reason:"Recursive public numeric function retained exactly; the new result is otherwise fully expanded and contains no new profile predicate."}};
  const inverse={schema:"p196-actual-matched-nine-phase-whole-parent-inverse-v1",parent_source:U.pin(PS),parent_audit:U.pin(PA),unchanged_binders:ps.binders,whole_source_parent:ps.result,whole_literal_parent:pa.result,old_source_tail:pTail,old_literal_tail:aTail,anchor,added_leaf:extra,alpha_map:alpha,complete_generic_result:gs.result,complete_instantiated_result:phase,source_first_conjunct_inverse:"Remove outer first conjunction to recover exact complete parent result.",tail_inverse:"Delete exactly the recorded added_leaf once from the second conjunction; every old parent/phase/point result is retained.",public_premises_added:0,same_witnesses:["j","k","m","s","v","w","x"],new_exit_witness:"matchedStop on the SAME original M/K functions",source:U.pin(source),audit:U.pin(audit)};
  const provenance={schema:"p196-actual-matched-nine-phase-provenance-v1",parent:{source:U.pin(PS),audit:U.pin(PA),packet:U.pin(F["parent.SOURCE_PACKET.json"]),peer:U.pin(F["parent_independent_582_22.json"]),checks:582,findings:22,native_admission:false},phase:{source:U.pin(GS),audit:U.pin(GA),peer:U.pin(F["phase10_independent_134_17.json"]),checks:134,findings:17,reproduction:U.pin(F["phase10_independent_REPRODUCTION.json"]),native_admission:false},proof:{source:"literal proof_template from complete saved builder inputs",pin:U.pin(I.proof_template),arguments:genericArgs.map((n,k)=>({parameter:n,actual:callArgs[k]})),new_private_proofs:0,new_scalar_census:false,existing_finite_induction_reused:true},scope:{full24_caller_unchanged:true,both_F5_alternatives_retained:true,F6_guard_conclusion_only:true,full_M8_finite_frontier_retained:true,new_K_exit_classification_claimed:false,whole_branch_exclusion_claimed:false,native:0,host:0,provider_original:0,ref:0,consumer_independent_review_pending:true}};
  findings.push(
    "The original24 caller and complete current-seventh public result are preserved byte-for-byte through exact first-conjunction and tail inverses.",
    "The SAME J/K/M/S/V/W/X records are returned; no ancestry witness or F5 alternative is reselected.",
    "Only the existing group3/F5=6 conclusion receives a finite K first-non9 result. The full F15 point and finite M8 frontier remain intact.",
    "The reviewed current-seventh result supplies M6=3 or12 internally; the actual caller receives no added M-prefix, room or carry premise.",
    "The SAME M record supplies N>=13, actual growth and the full M->K map. The SAME J/K row supplies K5=12.",
    "Actual canonical admissibility is obtained only for the retained M and K, with K=N+1 rewritten explicitly.",
    "The unchanged reviewed phase10 theorem is applied once with all10 explicit original arguments. Its finite induction and scalar helpers are not rerun or duplicated.",
    "The result includes the exact endpoint bound7<=stop<=N-5, Kstop!=9, every earlier K-nine column, every matched3/6 M phase, and the even-N center bound.",
    "Fresh matchedStop/matchedColumn/matchedCount/matchedHalf binders avoid capture by the older actual j/k and phase witnesses.",
    "The audit fully retains the literal parent and explicitly instantiates the complete phase10 result. Its public recursive numeric phaseBase is exactly recorded and printed, not silently replaced by an unproved parity formula.",
    "No exit-value classification, endless-nine assertion, branch contradiction or global P196 conclusion is added.",
    "This is author-reviewed source construction only. Independent consumer review and native verification remain pending; no host/native/provider-original/ref action occurred."
  );
  const outputs={};
  outputs["ActualElevenOlderThirdGroupThreeMatchedNinePhase.lean.txt"]=source;
  outputs["ImportedAudit.lean.txt"]=audit;
  outputs["ENDPOINTS.json"]=json(metadata);
  outputs["WHOLE_PARENT_INVERSE.json"]=json(inverse);
  outputs["SOURCE_PROVENANCE.json"]=json(provenance);
  outputs["PHASE_BASE_DEFINITION.lean.txt"]=phaseBase.text;
  const report={schema:"p196-author-actual-matched-nine-phase-review-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED_INDEPENDENT_PENDING",passed:checks.length,findings,checks,source:U.pin(source),audit:U.pin(audit),module,endpoint:name,argument_count:24,complete_public_header:ss.header,complete_literal_audit:aa.header,outputs:Object.fromEntries(Object.entries(outputs).map(([n,r])=>[n,U.pin(r)])),parent_review:U.pin(F["parent_independent_582_22.json"]),phase_review:U.pin(F["phase10_independent_134_17.json"]),qualification:provenance.scope,author_harness_history:{"bytes":1050,"sha256":"cd0fe5b57b689ad1d41bf109810f6a7f0092bbe41200fc95554dd165dd1164d0","git_blob":"d73686bf2fba65ea2b6e3dc09a8c44cd08e523b9"}};
  outputs["AUTHOR_REVIEW.json"]=json(report);
  return{outputs,report};
};
