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




function buildObstruction(I){
 const checks=[],C=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const S=I.source_template,A=I.audit_template,P=I.parent_source_raw,F=I.foundation_raw,spec=I.public_specs;
 for(const[key,raw]of[["parent_source",P],["parent_audit",I.parent_audit_raw],["parent_metadata",I.parent_metadata_raw],["foundation",F],["target_source",I.target_source_raw],["whole_word_report",I.whole_word_report_raw],["whole_word_reproduction",I.whole_word_reproduction_raw]])for(const k of["bytes","sha256","git_blob"])ck("exact "+key+" "+k,H.textPin(raw)[k]===I.pins[key][k]);
 const dp=JSON.parse(I.whole_word_report_raw),literal=JSON.stringify(I.target_word);
 ck("only exact prefix supplier import",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"]));
 ck("parent Foundation-only",eq([...P.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("exact target whole word and prefix",I.target_word.length===29&&eq(dp.target,I.target_word)&&eq(I.target_word.slice(0,9),[10,5,12,11,4,9,13,5,0]));
 ck("target matches finite witness source",I.target_source_raw.includes("(List.range 29).map qX = "+literal));
 ck("DATA is provenance only",dp.status==="NO_WHOLE_WORD_PREDECESSOR_DATA"&&dp.cases.every(c=>c.number_predecessor_words==="0"&&c.first_empty_target_column===8)&&!S.includes("REPORT.json"));
 const helpers=I.helper_names.map(name=>{const old=U.decl(P,name);ck("literal helper "+name,old===U.decl(S,name));return{name,pin:H.textPin(old),source:I.pins.parent_source};});
 const pNg=U.signature(P,"nongrowing_predecessor_prefix"),pG=U.signature(P,"growing_predecessor_prefix");
 ck("parent APIs exact full6",pNg.names.length===6&&pG.names.length===6);
 ck("nongrowing exact boundary carries",C(pNg.returnType).includes("[0,0,0,1,0,0,0]")&&C(pNg.returnType).includes("[0,0,1,0,0,0,1]"));
 ck("growing actual bit stays correlated",C(pG.returnType).includes("[9,15,6+9*backCarryqL2,14,9,9]")&&C(pG.returnType).includes("[0,0,1,backCarryqL2,1,1,1]")&&C(pG.returnType).includes("[1,1,backCarryqL2,1,0,0,0]"));
 const aa=[...A.matchAll(/^example\b/gm)],endpoints=[];
 ck("three exact public declarations",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),spec.names)&&aa.length===3);
 for(let i=0;i<3;i++){const name=spec.names[i],sg=U.signature(S,name),ag=U.signature(A.slice(aa[i].index),"","example");ck("complete public type "+name,C(sg.source_type)===C(spec.types[i]));ck("literal imported audit "+name,C(sg.source_type)===C(ag.source_type));ck("explicit arguments "+name,eq(sg.names,spec.args[i]));ck("full axiom query "+name,A.includes("#print axioms "+spec.module+"."+name)&&S.includes("#print axioms "+name));endpoints.push({name:spec.module+"."+name,arguments:sg.names,argument_count:sg.names.length,complete_public_header:sg.header,complete_type:sg.source_type,literal_audit_example:A.slice(aa[i].index,i+1<aa.length?aa[i+1].index:A.length).trim()});}
 ck("whole word retained in both full scopes",endpoints.slice(1).every(e=>e.complete_type.includes(literal)));
 ck("all positive predecessors and all digit splits quantified",C(endpoints[2].complete_type)===":¬∃(n:Nat)(e:Nat→Nat),0<n∧Canonical(Lychrel196.stepn)e29∧(List.range29).map(columnSume29)="+literal);
 ck("no proof admissions or native evaluator",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac|implemented_by|by_contra)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 ck("exact options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.includes("set_option "+x)&&A.includes("set_option "+x)));
 function tail(states,target,g){const out=[];for(const s of states)for(let q=0;q<=18;q++)for(let b=0;b<=1;b++){const a=Math.floor((q+s.a)/10),back=Math.floor((q+b)/10),lo=(q+s.a)%10,hi=(q+b)%10;if(back!==s.b||lo+(g?s.delay:hi)!==target)continue;out.push({q,a,b,...(g?{delay:hi}:{}),old:s});}return out;}
 const ng6=tail([{a:0,b:1}],13,false),ng7=tail(ng6,5,false),g6=tail([{a:1,b:0,delay:9}],13,true),g7=tail(g6,5,true);
 ck("complete NG column6",ng6.length===1&&ng6[0].q===16&&ng6[0].a===1&&ng6[0].b===1);
 ck("complete NG column7",ng7.length===1&&ng7[0].q===12&&ng7[0].a===1&&ng7[0].b===0);
 ck("complete G column6",g6.length===2&&g6.every(s=>s.q===3&&s.a===0)&&eq(g6.map(s=>[s.b,s.delay]),[[0,3],[1,4]]));
 ck("complete G column7",eq(g7.map(s=>[s.q,s.a,s.b,s.delay]),[[2,0,0,2],[2,0,1,3],[11,1,0,1],[11,1,1,2]]));
 const ninth=[];
 for(const[g,states]of[[false,ng7],[true,g7]])for(const s of states)for(let q=0;q<=18;q++)for(let b=0;b<=1;b++){if(Math.floor((q+b)/10)!==s.b)continue;const emission=(q+s.a)%10+(g?s.delay:(q+b)%10);ninth.push({growing:g,prior_low:s.a,prior_back:s.b,...(g?{delay:s.delay}:{}),q,inner_back:b,emission});ck("positive ninth port "+ninth.length,emission>0);}
 ck("NG sharp minimum1",Math.min(...ninth.filter(x=>!x.growing).map(x=>x.emission))===1);
 ck("G sharp minimum1",Math.min(...ninth.filter(x=>x.growing).map(x=>x.emission))===1);
 const ng=C(U.decl(S,"ng_ninth_positive")),g=C(U.decl(S,"g_ninth_positive")),join=C(U.decl(S,"positive_ninth")),numeric=C(U.decl(S,"whole_x_word_no_numeric_predecessor")),whole=C(U.decl(S,"whole_x_word_no_folded_predecessor"));
 ck("NG actual sixth/seventh conclusions",ng.includes("q6=16∧carryq7=1∧backCarryqL7=1")&&ng.includes("q7=12∧carryq8=1∧backCarryqL8=0"));
 ck("NG ninth uses actual equations",ng.includes("ng_relationqL8ha(byomega)hg")&&ng.includes("low_boundsq8"));
 ck("G actual q5/carry6 and q6",g.includes("(hQ5:q5=9)(hLow6:carryq6=1)")&&g.includes("q6=3∧carryq7=0"));
 ck("G actual delayed positivity",g.includes("havehPositive:0<backOutputqL7:=byomega")&&g.includes("g_emissionqL8(byomega)(byomega)hg"));
 ck("reflected emission index normalized",C(U.decl(S,"g_emission")).includes("havehind:L-1-(i-1)=L-i:=byomega"));
 ck("parent applications full6",join.includes("nongrowing_predecessor_prefixqLha(byomega)hghp6")&&join.includes("growing_predecessor_prefixqLha(byomega)hgOnehp6"));
 ck("carry zero/one derived",join.includes("carry_boundedqLha.2.2.1L(Nat.le_reflL)")&&join.includes("havehgOne:carryqL=1:=byomega"));
 ck("whole word room derived",whole.includes("havehSize:L=29")&&whole.includes("havehSize:L+1=29"));
 ck("canonical predecessor chosen from positivity",numeric.includes("canonical_existsnhn"));
 ck("actual next representation",numeric.includes("representation_nextnd(columnSumdL)Lhc(fun__=>rfl)"));
 ck("SAME canonical width aligned",numeric.includes("(DecimalQuantitativeMass.decimalLength_of_canonical(Lychrel196.stepn)f(nextWidth(columnSumdL)L)hf).symm.trans(DecimalQuantitativeMass.decimalLength_of_canonical(Lychrel196.stepn)e29he)"));
 ck("accepted inverse API qualified",numeric.includes("(ReverseAddInverse.same_width_step_eq_iff_pair_sums(Lychrel196.stepn)(Lychrel196.stepn)fe29hf29he).mprfl"));
 ck("actual column transport exact",numeric.includes("exact(hRep29ihi).symm.trans(hSameihi)"));
 for(let i=0;i<29;i++)ck("whole target column "+i,numeric.includes("hNext"+i+"(bydecide)"));
 ck("whole impossibility applied to SAME input",numeric.includes("whole_x_word_no_folded_predecessor(columnSumdL)LhahWidth(hMap.transhWord)"));
 ck("author namespace repair exact inverse",S.replace("ReverseAddInverse.same_width_step_eq_iff_pair_sums","same_width_step_eq_iff_pair_sums")===I.history.source_before_namespace);
 const apiNames=["same_width_step_eq_iff_pair_sums","decimalLength_of_canonical","canonical_exists","representation_next","canonical_admissible","back_column_equation","folded_emission_overflow"],apis=apiNames.map(name=>{const body=U.decl(F,name);ck("required Foundation API "+name,body.length>0);return{name,body,pin:H.textPin(body)};});
 const findings=["The exact first-six full6/6 supplier is imported; its original proof is not duplicated.","Seven private helpers are copied literally and tracked separately from public APIs.","Only columns6/7/8 add analytic proof work, with SAME actual carries and coefficients.","NG forces q6=16,q7=12,low8=1,back8=0 and positive ninth output.","G forces q6=3, then q7=2 or11; all delayed ninth digits are positive.","The actual reflected bit at2 remains correlated and unrestricted.","The generic theorem has only q,L,Admissible,9<=L and the exact nine-column output prefix.","The whole-word theorem derives predecessor room from nextWidth=29 internally.","The zero-argument numeric theorem excludes every positive predecessor and every canonical digit split of its successor.","representation_next and decimalLength_of_canonical align the actual successor width before same-width inverse transport.","All29 target columns are explicitly transported; no tail or digit-split assumption is introduced.","The target is the exact new mod99-compatible qX; its valid forward-history certificate is unchanged.","Complete inverse DATA is provenance, never a Lean proof premise.","One author-only API namespace qualification is preserved; statements and audit did not change.","A pre-dispatch checker-construction syntax error was corrected; no checker execution or Git mutation occurred in that failed call.","No actual196 theorem, all-group3 exclusion, native acceptance or accepted-parent claim is made."];
 const metadata={schema:"p196-new-qX-obstruction-endpoints-v1",module:spec.module,status:"SOURCE_ONLY_UNCOMPILED",source:H.textPin(S),audit:H.textPin(A),literal_imports:["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"],full_endpoints:3,arities:endpoints.map(e=>e.argument_count),endpoints,parent_source:I.pins.parent_source,parent_status:"SOURCE_ONLY_NATIVE_PENDING"};
 const history={schema:"p196-new-qX-obstruction-author-history-v1",description:I.history.description,original_source:H.textPin(I.history.source_before_namespace),current_source:H.textPin(S),delta:{old:"same_width_step_eq_iff_pair_sums",new:"ReverseAddInverse.same_width_step_eq_iff_pair_sums",occurrences:1},source_statement_changed:false,audit_changed:false,preparation_error:"SyntaxError: Identifier 'findings' has already been declared",preparation_error_phase:"Unpublished Functions script parse; before any tool dispatch or author checker execution.",native_failure_claim:false};
 const report={schema:"p196-new-qX-obstruction-author-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY",checks,passed:checks.length,findings,findings_count:findings.length,source:H.textPin(S),audit:H.textPin(A),tail_ports:{ng6,ng7,g6,g7,ninth},helper_bindings:helpers,foundation_apis:apis,full_endpoint_table:endpoints,scope:I.scope,operations:{native:0,host:0,provider_original:0,ref:0,old_graph:0,whole_DP_rerun:0}};
 const provenance={schema:"p196-new-qX-obstruction-provenance-v1",pins:I.pins,helper_bindings:helpers,parent_status:"SOURCE_ONLY_NATIVE_PENDING",source_status:"SOURCE_ONLY_UNCOMPILED"};
 return{source:S,audit:A,metadata,report,files:{"GroupThreeXWholeWordPredecessorObstruction.lean":S,"ImportedAudit.lean":A,"ENDPOINTS.json":U.json(metadata),"AUTHOR_REVIEW.json":U.json(report),"PROVENANCE.json":U.json(provenance),"AUTHOR_HISTORY.json":U.json(history),"history/source_before_inverse_namespace.lean":I.history.source_before_namespace}};
}
