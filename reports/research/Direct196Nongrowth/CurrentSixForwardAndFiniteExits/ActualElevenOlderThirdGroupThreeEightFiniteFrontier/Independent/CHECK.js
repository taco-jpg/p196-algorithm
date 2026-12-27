const H=(()=>{const H=(()=>{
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


return H;})();

function compact(s){return s.replace(/\s/g,"");}
function declaration(s,mark){let p=s.indexOf(mark);if(p<0)throw Error("missing "+mark);p+=mark.length;const groups=[];while(true){while(/\s/.test(s[p]||""))p++;if(s[p]!=="(")break;const a=p;let d=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);groups.push(s.slice(a,p));}while(/\s/.test(s[p]||""))p++;if(s[p]!==":")throw Error("colon");const end=s.indexOf(":=",p);return{groups,args:groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)),result:s.slice(p+1,end).trim()};}
function firstConj(s){s=s.trim();if(s[0]!=="(")throw Error("outer");let d=0,p=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);return{first:s.slice(1,p-1).trim(),tail:s.slice(p).trim()};}
function privatePart(s,name){const a=s.indexOf("private theorem "+name);if(a<0)throw Error(name);let end=s.length;for(const key of["\nprivate theorem ","\ntheorem "]){const p=s.indexOf(key,a+1);if(p>=0)end=Math.min(end,p);}return s.slice(a,end).trim();}
function between(s,a,b){const x=s.indexOf(a);if(x<0)throw Error(a);const y=s.indexOf(b,x+a.length);if(y<0)throw Error(b);return s.slice(x,y).trim();}
function argumentsOf(s){const xs=[];let d=0,word="";for(const c of s.trim()){if(/\s/.test(c)&&d===0){if(word){xs.push(word);word="";}continue;}word+=c;if(c==="(")d++;if(c===")")d--;}if(word)xs.push(word);return xs;}

input.build_input=JSON.parse(input.build_input_raw);

const checks=[],findings=[];function check(name,ok,details=null){if(!ok)throw Error(name);checks.push({name,pass:true,...(details===null?{}:{details})});}
const {X}=new Function(input.build_input.engine+"return {X};")();
for(const[k,pin]of Object.entries(input.pins))check(k+"_whole_pin",H.textPin(input[k]).git_blob===pin);
const d=declaration(input.source,"theorem actual196_older_third_group3_eight_finite_frontier"),a=declaration(input.audit,"example"),p=declaration(input.parent_source,"theorem actual196_older_third_group3_forward_necessity"),pa=declaration(input.parent_audit,"example"),g=declaration(input.shared_source,"theorem residual_third_six_seven_nine_frontier");
check("original24_source",d.args.length===24,d.args);check("original24_audit",a.args.length===24);
check("entire_source_binders_unchanged",d.groups.join("\n")===p.groups.join("\n"));
check("entire_audit_binders_unchanged",a.groups.join("\n")===pa.groups.join("\n"));
check("source_audit_caller_identity",d.groups.join("\n")===a.groups.join("\n"));
check("whole_source_parent",firstConj(d.result).first===p.result);
check("whole_expanded_audit_parent",firstConj(a.result).first===pa.result);
const dt=firstConj(d.result).tail.replace(/^∧/,"").trim(),at=firstConj(a.result).tail.replace(/^∧/,"").trim(),pt=firstConj(p.result).tail.replace(/^∧/,"").trim(),pat=firstConj(pa.result).tail.replace(/^∧/,"").trim();
function lastGuard(t){const needle="(wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →",start=t.lastIndexOf(needle);if(start<0)throw Error("Guard absent");let depth=0;for(let j=start;j<t.length;j++){if(t[j]==="(")depth++;if(t[j]===")"&&--depth===0)return t.slice(start,j+1);}throw Error("Guard unclosed");}
const ng=lastGuard(dt),ag=lastGuard(at),og=input.build_input.old_extra.replace(/^\s*∧\s*/,"").trim();
check("unique_old_guard",pt.split(og).length===2);check("unique_new_guard",dt.split(ng).length===2);
check("same_source_tail_inverse",dt.replace(ng,og)===pt);
check("same_expanded_audit_tail_inverse",at.replace(ag,og)===pat);
check("fresh_source_and_audit_leaf_identical",ng===ag);

const oldW=X.split(og,"→"),newW=X.split(ng,"→"),oldF=X.split(oldW[1],"→"),newF=X.split(newW[1],"→");
check("group_guard_unchanged",oldW[0]===newW[0]);check("F15_guard_unchanged",oldF[0]===newF[0]);
check("F15_only_on_conclusion",!d.groups.some(s=>/columnSum f U 5/.test(s)));
const newR=X.split(newF[1],"∧"),newM=X.split(newR[1],"→");
check("whole_old_forward_necessity_retained",X.strip(newR[0])===X.strip(oldF[1]));
check("M8_guard_exact",compact(newM[0])==="(columnSummN)6=8");
check("M8_not_caller",!d.groups.some(s=>/columnSum m N/.test(s)));
check("fresh_count_binders",newM[1].includes("∃ phaseCount : Nat")&&newM[1].includes("∀ phaseIndex : Nat")&&!newM[1].includes("∀ k :"));
check("fresh_finite_conclusion_literal",!/CycleExitRows|CyclePair|NineStep/.test(newM[1]));
function row(i,base,exit){const wf=exit?14:9,wl=exit?1:0;return [
"(columnSum w Q) "+i+" = "+wf,"(columnSum v R) "+i+" = 9","(columnSum s P) "+i+" = 9","(columnSum m N) "+i+" = 0",
"(columnSum x T) "+i+" = "+base+" + 9 * backCarry (columnSum x T) T "+i,
"carry (columnSum x T) ("+i+"+1) = backCarry (columnSum x T) T "+i,
"carry (columnSum w Q) ("+i+"+1) = "+wl,"carry (columnSum v R) ("+i+"+1) = 0","carry (columnSum s P) ("+i+"+1) = 1",
"backCarry (columnSum w Q) Q ("+i+"+1) = 1","backCarry (columnSum v R) Q ("+i+"+1) = 1","backCarry (columnSum s P) Q ("+i+"+1) = 1"].join(" ∧ ");}
const exit=row("(8+2*phaseCount)",8,true),pair="("+row("(8+2*phaseIndex)",3,false)+") ∧ ("+row("(8+2*phaseIndex+1)",6,false)+")";
const finite="(columnSum m N) 8 ≤ 4 ∧ ∃ phaseCount : Nat, 8+2*phaseCount < T ∧ ("+exit+") ∧ ∀ phaseIndex : Nat, phaseIndex < phaseCount → ("+pair+")";
check("entire_finite_literal_independently_constructed",compact(newM[1])===compact(finite));
check("all12_exit_fields",exit.split(" ∧ ").length===12);
check("both_complete12_field_prior_steps",pair.split(" ∧ ").length===24);
check("strict_exit_room_is_T",finite.includes("8+2*phaseCount < T"));
check("empty_earlier_interval_retained",!newM[1].includes("0 < phaseCount"));
const marker="theorem actual196_older_third_group3_eight_finite_frontier",body=input.source.slice(input.source.indexOf(":= by",input.source.indexOf(marker)));
check("whole_upstream_transport_literal",between(body,"  have hPQ :","  have hW0 :")===between(input.parent_source,"  have hPQ :","  have hNQ :"));
const supplier="ResidualThirdZeroNineFrontier.residual_third_six_seven_nine_frontier";
const start=body.indexOf(supplier)+supplier.length,args=argumentsOf(body.slice(start,body.indexOf("\n  obtain ⟨hBound",start)));
const expected=["(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)","(columnSum m N)","T","Q","8","6","hxAdm","hwAdm","hvAdmQ","hsAdmQ","hQT","(by decide)","(by omega)","hXGrow","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hW0","(Or.inl rfl)","hFrame8"];
check("supplier_full27",g.args.length===27&&args.length===27);
for(let j=0;j<27;j++)check("supplier_argument_"+(j+1)+"_"+g.args[j],compact(args[j])===compact(expected[j]),{actual:args[j],expected:expected[j]});

const eight=X.split(X.project(oldF[1],[2,2]),"∨")[0];
const expectedFrame=[
"columnSum x T 7 = 6 + 9 * backCarry (columnSum x T) T 7",
"carry (columnSum x T) 8 = backCarry (columnSum x T) T 7",
"carry (columnSum w Q) 8 = 0","carry (columnSum v R) 8 = 0","carry (columnSum s P) 8 = 1",
"backCarry (columnSum w Q) Q 8 = 1","backCarry (columnSum v R) Q 8 = 1","backCarry (columnSum s P) Q 8 = 1"];
const norm=s=>compact(s).replace(/\(columnSum([a-z])([A-Z])\)(?=\d)/g,"columnSum$1$2");
for(let j=0;j<8;j++)check("retained_phase_field_"+(j+1),norm(X.project(eight,[...Array(10+j).fill(2),1]))===norm(expectedFrame[j]));
const fp=body.indexOf("  have hFrame8 :")+"  have hFrame8 :".length,frame=body.slice(fp,body.indexOf(":= by",fp)).trim();
check("complete_actual_phase_frame",norm(frame)===norm(expectedFrame.join(" ∧ ")));
check("M17_removed_only_under_M8_guard",body.includes("(hM8.symm.trans hSeventeen.1)"));
check("actual_W0_from_retained_prefix",body.includes("congrArg (fun values : List Nat => values[0]!) hGroup"));
check("old_T_room_available",compact(p.result).includes("12≤T")&&body.includes("hx, hT12, hXW"));
check("phase7_exit_removed_by_6_ne_7",body.includes("((by decide : (6 : Nat) ≠ 7) hSeven.1)"));
check("all_prior_pair_fields_transported",body.includes("simpa only [ResidualThirdZeroNineFrontier.CyclePair,\n    ResidualThirdZeroNineFrontier.NineStep] using hEarlierPairs phaseIndex hEarlier"));
check("source_has_only_two_imports",input.source.match(/^import .*$/gm).length===2);
const clean=input.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no_admission_holes",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(clean));
check("no_new_scalar_helper",!/^private theorem /m.test(input.source));
const full="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier.actual196_older_third_group3_eight_finite_frontier";
for(const query of ["#check @","#print ","#print axioms "])check("literal_audit_query_"+query.trim(),input.audit.includes(query+full));
check("literal_audit_full24_application",compact(input.audit).includes(compact("exact "+full+" "+d.args.join(" "))));
const parentPeer=JSON.parse(input.parent_review),sharedPeer=JSON.parse(input.shared_review);
check("prior_actual299_bound_without_rerun",parentPeer.passed===299);
check("later_shared309_bound_without_rerun",sharedPeer.passed===309);
check("frozen_peer_pending_label_retained",input.build_input.authorities.shared.peer_status.includes("pending"));
const constructed=new Function(input.builder)()(input.build_input);
for(const[k,pin]of Object.entries(input.output_pins)){const actual=H.textPin(constructed[k]);check("complete_constructed_"+k,actual.git_blob===pin.git_blob&&actual.bytes===pin.bytes&&actual.sha256===pin.sha256,actual);}
findings.push(
"All24 original caller binders and the entire source and expanded-audit parents remain exact.",
"The strengthened final record retains the SAME actual J/K/M/S/V/W/X witnesses; a single leaf replacement recovers the prior record.",
"The group3, F5=15 and M6=8 restrictions occur only on the conclusion side. The original F5=6 and M17 alternatives remain.",
"The complete earlier forward necessity is retained inside the strengthened F15 leaf.",
"The full27 supplier is applied once to the same rows at i=8,a=6; all27 arguments match their declared roles.",
"The eight phase fields are the exact retained M8 fields of the full34 result, not additional assumptions.",
"The M17 case is rejected only under the explicit M8 guard by 8!=17.",
"The complete upstream admissibility, widths, nongrowth clocks and maps are literal copies of the previously reviewed actual adapter.",
"Actual W0=1 is extracted from the existing W prefix. The retained T>=12 provides the supplier's previous-column room.",
"At a=6, the alternative exit has premise6=7 and is impossible; the W14 exit retains all12 actual digit/carry fields.",
"The complete finite literal was independently constructed: M8<=4, a count ending below T, and the full W14/V9/S9/M0/X-base8 exit.",
"Every prior pair explicitly retains both12-field steps with X bases3 and6. Finite counters do not capture the canonical k/K witness.",
"The immediate zero-count exit remains permitted; no positive-count or endless-nine assertion is introduced.",
"The entire fresh source leaf equals its expanded imported-audit leaf, including every outgoing reflected carry.",
"The unchanged actual299 and shared309 reviews are bound by whole exact bodies without reexecuting their suites.",
"The frozen shared-peer-pending label is preserved. This later independent309 dependency binding is recorded separately.",
"All five complete generated output bodies reproduce their immutable source, audit, provenance, inverse and endpoint identities.",
"This is source/API/mathematical attachment review only. No new local census, whole-word realization, Lean execution or P196 resolution is claimed."
);
return {schema:"p196-actual-M8-finite-frontier-root-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",passed:checks.length,findings:findings.length,checks,finding_details:findings,source:input.pins.source,audit:input.pins.audit,whole_public_header:{groups:d.groups,result:d.result},whole_literal_audit:{groups:a.groups,result:a.result},new_guard:ng,independently_constructed_finite:finite,supplier_arguments:args,dependency_reviews:{actual:[299,22],shared:[309,21],reexecuted:false},construction_outputs:input.output_pins,native:0,provider_original:0,admission:false,whole_P196:"UNDECIDED"};
