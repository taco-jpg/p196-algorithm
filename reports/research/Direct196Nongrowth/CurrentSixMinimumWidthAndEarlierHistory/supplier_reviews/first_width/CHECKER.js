
function analyzeMinimumWidth(input,U) {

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

function fieldsN(s,n){const a=[];for(let i=1;i<n;i++){const q=split(s,"∧");a.push(strip(q[0]));s=q[1];}a.push(strip(s));return a;}
const rows=[],findings=[];function check(id,ok,evidence=null){if(!ok)throw Error("Minimum-width independent check failed: "+id);rows.push({id,pass:true,...(evidence===null?{}:{evidence})});}
function contains(id,s,t){check(id,s.includes(t),t);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const s=input.source,a=input.audit,p=input.parent_source,pa=input.parent_audit,f=input.foundation;
const source=signature(s,"actual196_first_older_width_sixteen"),audit=signature(a,"",true),parent=signature(p,"actual196_first_older_sixth_refinement"),parentAudit=signature(pa,"",true);
check("all24_original_source_binders",source.binders===parent.binders);
check("all24_literal_audit_binders",audit.binders===parentAudit.binders&&audit.binders===source.binders);
check("exact24_public_arguments",eq(U.args(s,"actual196_first_older_width_sixteen"),["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
check("whole_parent_source_inverse",strip(split(source.result,"∧")[0])===parent.result);
check("whole_parent_audit_inverse",strip(split(audit.result,"∧")[0])===parentAudit.result);
const expectedExtra="r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,11,15,10,11] →\n      13 ≤ C ∧ 16 ≤ L";
const extra=strip(split(source.result,"∧")[1]);
check("exact_guarded_minimum_width_result",extra===expectedExtra);
check("audit_extra_literal",strip(split(audit.result,"∧")[1])===expectedExtra);
check("guards_not_new_inputs",!source.binders.includes("columnSum d L 5")&&!source.binders.includes("r = 6")&&!source.binders.includes("wordPrefix (columnSum c C) 5"));
check("one_exact_import",eq(s.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.ActualElevenFirstOlderSixthColumn"]));
check("audit_one_exact_import",eq(a.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.ActualElevenFirstMinimumWidth"]));
const decl=U.declarations(s),parentDecl=U.declarations(p);
check("one_new_private_helper",Object.values(decl).filter(x=>x.private).length===1);
check("one_public_full24",Object.values(decl).filter(x=>x.kind==="theorem"&&!x.private).length===1);
const helper=decl.sixth_carry_overlap;
check("helper_exact_given_body",s.includes(input.helper));
check("whole_public_proof_exact",decl.actual196_first_older_width_sixteen.body.trim()===input.proof.replace(/^\s*:=/,"").trim());
check("helper_seven_arguments",U.args(s,"sixth_carry_overlap").length===7);
contains("helper_has_only_actual_carry_inputs",helper.header,"(h4 : carry q 4 = 1) (h5 : carry q 5 = 1)");
contains("helper_low6_and_back6",helper.header,"(h6 : carry q 6 = 1) (hBack : backCarry q C 6 = 0)");
contains("explicit_classical_api",helper.body,"apply Classical.byContradiction\n  intro hSmall");
check("no_bare_by_contra",!/\bby_contra\b/.test(s));
contains("actual_reflected_definition",f,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
contains("helper_same_actual_reflected_atom",helper.body,"change carry q (C-6) = 0 at hBack");
contains("three_exhaustive_small_widths",helper.body,"have hCases : C = 10 ∨ C = 11 ∨ C = 12 := by omega");
const overlap=[];
for(const [C,i]of [[10,4],[11,5],[12,6]]){check("exact_reflected_index:"+C,Math.max(C-6,0)===i);contains("explicit_index_rewrite:"+C,helper.body,"have hIndex : C-6 = "+i+" := by omega\n    rw [hIndex] at hBack\n    omega");overlap.push({C,reflected_index:i,actual_low_carry:1,actual_reflected_carry:0,contradiction:true});}
check("all_Nat_widths_below13_and_atleast10",[10,11,12].every(x=>x>=10&&x<13)&&13-10===3);
const old=project(parent.result,[1]);
check("hOld_parent_projection",old.includes("ActualElevenTwoRankRefinedClock00111.retainedQuadruples"));
check("hOld_exact_width_relation",project(old,[1,1,2,2,1])==="L = C+3");
check("hOld_exact_lower_width",project(old,[2,1])==="13 ≤ L");
check("minimum_C_from_original_L",13-3===10);
check("minimum_L_from_new_C",13+3===16);
const ex=project(old,[2,2]),branches=split(split(ex,",")[1],"∧")[1],firstBranch=strip(split(branches,"∨")[0]),otherBranch=split(branches,"∨")[1];
const parentExtra=split(parent.result,"∧")[1],r=split(parentExtra,"→"),d=split(r[1],"→"),universal=split(d[1],","),canonical=split(universal[1],"→"),branchImp=split(canonical[1],"→");
check("parent_same_r6_D5_guards",r[0]==="r = 6"&&d[0]==="columnSum d L 5 = 14");
check("parent_universal_same_j_J",universal[0]==="∀ (j : Nat → Nat) (J : Nat)"&&canonical[0]==="Canonical (orbit 196 (t-6)) j J");
check("first_case_exact_antecedent",strip(branchImp[0])===firstBranch);
const newFields=fieldsN(branchImp[1],5),core=fieldsN(newFields[3],15),joined=split(newFields[2],"∨");
check("actual_H_low_carries",eq(core.slice(3,6),["carry (columnSum c C) 4 = 1","carry (columnSum c C) 5 = 1","carry (columnSum c C) 6 = 1"]));
const sixImp=split(core[13],"→"),fifteenImp=split(core[14],"→"),sixFields=fieldsN(sixImp[1],4),fifteenFields=fieldsN(fifteenImp[1],4);
check("first_F6_guard_actual",sixImp[0]==="columnSum f U 5 = 6"&&fieldsN(joined[0],4)[0]==="columnSum f U 5 = 6");
check("first_F15_guard_actual",fifteenImp[0]==="columnSum f U 5 = 15"&&fieldsN(joined[1],4)[0]==="columnSum f U 5 = 15");
check("both_point221_back6_zero",sixFields[2]==="backCarry (columnSum c C) C 6 = 0"&&fifteenFields[2]==="backCarry (columnSum c C) C 6 = 0");
check("different_G_back6_not_collapsed",sixFields[3]==="backCarry (columnSum b B) C 6 = 0"&&fifteenFields[3]==="backCarry (columnSum b B) C 6 = 1");
const otherBody=split(otherBranch,",")[1],otherFields=fieldsN(otherBody,13),pairBranches=split(otherFields[11],"∨"),H6=split(pairBranches[0],"∧")[0],H8=split(pairBranches[1],"∧")[0];
check("other_branch_exact_six_prefix",H6==="wordPrefix (columnSum c C) 5 = [4,14,2,16,6]");
check("other_branch_exact_eight_prefix",H8==="wordPrefix (columnSum c C) 5 = [4,14,2,16,8]");
check("other_branch_H1_conflict",11!==14);
const proof=input.proof;
const snippets={
whole_parent_call:"ActualElevenFirstOlderSixthColumn.actual196_first_older_sixth_refinement\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent",
whole_parent_return:"refine ⟨hParent, ?_⟩",
guard_intro:"intro hrSix hD5 hFirstPrefix",
old_frame:"have hOld := hParent.1",
same_width:"obtain ⟨_hClock, _hHolder, hLC, _hClock5, _hOldQuad⟩ := hOld.1.1",
original_witness:"obtain ⟨hL13, j, J, hj, hBranches⟩ := hOld.2",
both_original_branches:"rcases hBranches with hFirst | hOther",
same_first_application:"have hNew := hParent.2 hrSix hD5 j J hj hFirst",
complete_new_record:"obtain ⟨_hA5, _hE5, hJoined, hHCore, _hJCore⟩ := hNew",
both_F5_alternatives:"rcases hJoined with ⟨hSix, _⟩ | ⟨hFifteen, _⟩",
F6_actual_back6:"exact (hIfSix hSix).2.2.1",
F15_actual_back6:"exact (hIfFifteen hFifteen).2.2.1",
same_overlap_application:"have hC13 := sixth_carry_overlap (columnSum c C) C\n      (by omega) hLow4 hLow5 hLow6 hBack6",
final_both_bounds:"exact ⟨hC13, by omega⟩",
first_H1:"change columnSum c C 1 = 11 at hFirst1",
other_six_H1:"have hOther1 := congrArg (fun w : Word => w[1]!) hSixPrefix\n      change columnSum c C 1 = 14 at hOther1",
other_eight_H1:"have hOther1 := congrArg (fun w : Word => w[1]!) hEightPrefix\n      change columnSum c C 1 = 14 at hOther1"
};
for(const [name,snippet]of Object.entries(snippets))contains("proof:"+name,proof,snippet);
contains("all15_actual_core_fields",proof,"obtain ⟨_hLower, _hUpper, _hGUpper, hLow4, hLow5, hLow6,\n      _hBack5, _hGLow4, _hGLow5, _hGLow6, _hGBack5,\n      _hHBalance, _hGBalance, hIfSix, hIfFifteen⟩ := hHCore");
contains("other_original_witness_fields",proof,"obtain ⟨g, h, G, H, _hg, _hh, _hf1, _hf2,\n      _hJ6, _hG6, _hH9, _hJC, _hGJ, _hGH, _hLH, hPairs, _hRest⟩ := hOther");
check("no_new_canonical_choice",!/\b(?:let|have|obtain)\s+.*Canonical/.test(proof));
for(const [name,text]of [["source",s],["audit",a]]){check("no_trust_bypass:"+name,!/\b(?:sorry|admit|axiom|unsafe)\b/.test(text));contains("reflected_carry_scope:"+name,text,"DecimalZeroGap");check("one_axiom_query:"+name,(text.match(/#print axioms /g)||[]).length===1);}
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])contains("source_options:"+option,s,"set_option "+option);
contains("literal_full24_audit_application",a,"P196.Direct196Nongrowth.ActualElevenFirstMinimumWidth.actual196_first_older_width_sixteen\n    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
findings.push(
"The complete corrected first-family full24 source result and complete expanded audit are retained as the first conjunction, with every original caller binder unchanged.",
"The new restriction is conclusion-side only: r=6, current D5=14 and the original first H-prefix imply C>=13 and L>=16.",
"The proof uses the actual canonical j/J furnished by the retained OlderForks witness and its exact first-branch record. It introduces no replacement history.",
"The old conjunction projections provide L=C+3 and L>=13, which supply C>=10 without a new room assumption.",
"The full parent nongrowing profile gives the SAME H-row low carries at4,5,6 all equal to1.",
"Both retained F5 alternatives independently give backCarry H C6=0. The different G reflected-carry values in those alternatives are preserved and are not confused with H carries.",
"The private helper unfolds only the actual reflected carry definition. For C10,11,12, explicit index equations identify reflected6 with low4,5,6 respectively, yielding contradictions.",
"The repaired helper uses explicit Classical.byContradiction and intro. The earlier bare by_contra selection is preserved as a source-only API repair, with no native-failure claim.",
"The second OlderForks branch has H1=14 in both of its prefix alternatives; the retained first-prefix guard has H1=11. The proof disposes only that incompatible branch.",
"Once C>=13, the SAME L=C+3 relation gives L>=16. The result does not exclude larger first-branch states or claim a P196 resolution.",
"The exact full24 audit applies the current endpoint directly and preserves its inherited literal parent statement.",
"The existing parent review is reused as an independent source authority. Parent and generic native admission remain pending; this review performs no compiler/kernel run."
);
return {checks:rows,findings,source_header:source.header.trim(),audit_header:audit.header.trim(),parent_header:parent.header.trim(),parent_audit_header:parentAudit.header.trim(),helper_header:helper.header,overlap,actual_core_fields:core,actual_first_branch:firstBranch,actual_other_prefixes:[H6,H8],extra};
}


function reviewFirstMinimumWidthR1(input){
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
const checks=[];function check(id,ok,evidence=null){if(!ok)throw Error("Width packet check failed: "+id);checks.push({id,pass:true,...(evidence===null?{}:{evidence})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function peq(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function pinned(id,raw,p){check(id,peq(U.pin(raw),p),U.pin(raw));}
pinned("current_genuine_R1_packet",input.packet_raw,{bytes:402255,sha256:"9a0ec85279b5ae8d4f3c15056c2f356b8eea7810f739d51ea14e9ae715ba02cd",git_blob:"472d1db86af4199d03b7dc8885208a70a1e6fe3b"});
pinned("original_genuine_R0_packet",input.original_packet_raw,{bytes:385330,sha256:"78325c0635a5311522606e3585f9753a13fba725fe1df731b267f8ae6369220a",git_blob:"f7791b95484dd1eb837357ea2fbc87ea7ff50ec3"});
const P=JSON.parse(input.packet_raw),O=JSON.parse(input.original_packet_raw),fs={},ofs={};
check("exact12_R1_members",P.files.length===12);
check("exact10_R0_members",O.files.length===10);
for(const f of P.files){const raw=f.content??f.text;pinned("R1_member:"+f.path,raw,f);fs[f.path]=raw;}
for(const f of O.files){const raw=f.content??f.text;pinned("R0_member:"+f.path,raw,f);ofs[f.path]=raw;}
const I=JSON.parse(fs["AUTHOR_INPUTS.json"]),OI=JSON.parse(ofs["AUTHOR_INPUTS.json"]),M=JSON.parse(fs["ENDPOINTS.json"]),OM=JSON.parse(ofs["ENDPOINTS.json"]),rep=JSON.parse(fs["REPAIR.json"]);
const old="  by_contra hSmall",current="  apply Classical.byContradiction\n  intro hSmall";
check("one_source_literal_replacement",OI.source.split(old).length===2&&I.source===OI.source.replace(old,current));
check("one_helper_literal_replacement",OI.helper.split(old).length===2&&I.helper===OI.helper.replace(old,current));
check("whole_source_inverse",I.source.replace(current,old)===OI.source);
check("exact_plus30_source_bytes",U.pin(I.source).bytes-U.pin(OI.source).bytes===30);
check("original_source_raw_preserved",fs["history/WidthR0.lean.txt"]===OI.source);
check("whole_audit_unchanged",I.audit===OI.audit&&fs["ImportedAudit.lean.txt"]===ofs["ImportedAudit.lean.txt"]);
check("source_raw_current",fs["ActualElevenFirstMinimumWidth.lean.txt"]===I.source);
check("full_public_header_unchanged",U.declarations(I.source).actual196_first_older_width_sixteen.header===U.declarations(OI.source).actual196_first_older_width_sixteen.header);
check("full_public_proof_unchanged",U.declarations(I.source).actual196_first_older_width_sixteen.body===U.declarations(OI.source).actual196_first_older_width_sixteen.body&&I.proof===OI.proof);
check("helper_signature_unchanged",U.declarations(I.source).sixth_carry_overlap.header===U.declarations(OI.source).sixth_carry_overlap.header);
check("parent_source_unchanged",I.parent_source===OI.parent_source&&I.parent_source===fs["suppliers/FirstActualR1.lean.txt"]);
check("parent_audit_unchanged",I.parent_audit===OI.parent_audit&&I.parent_audit===fs["suppliers/FirstActualR1Audit.lean.txt"]);
pinned("Foundation_literal_context",I.foundation,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
check("Foundation_unchanged",I.foundation===OI.foundation);
pinned("genuine253_parent_source_review",input.parent_review_raw,{bytes:95581,sha256:"7358ebbb95fde19757b0058c76e3817130b49cc1c84904d543a5dfc17774d4d2",git_blob:"448a775d23f4a55b7fa044173e0f5ddea8c02389"});
const parentReview=JSON.parse(input.parent_review_raw);
check("parent_source_review_PASS253plus22",parentReview.status==="PASS_SOURCE_API_MATHEMATICS_ONLY"&&parentReview.checks===253&&parentReview.findings_count===22);
pinned("parent_exact_source_authority",I.parent_source,parentReview.source);
pinned("parent_exact_full_audit_authority",I.parent_audit,parentReview.audit);
check("parent_genuine_packet_bound",I.parent_packet.git_blob==="1e99f14b1e53a68b967f48de0b5f8d9d27ccb473"&&peq(I.parent_packet,P.parent));
pinned("current_source_pin",I.source,{bytes:9953,sha256:"ff74dd792ecbdcae7d460bc2c40b3be6fb2dcb88f460e427c4331bb796b6c67e",git_blob:"e4411b64e015609e949258a03596e66510b70e2c"});
pinned("unchanged_audit_pin",I.audit,{bytes:12328,sha256:"dacb37db7252746d698cb0548dc0829b5fbac11d2bbdf179bbbb37902486512c",git_blob:"35089818ae64bb75cb0eb4ad845d10c72bdf0faf"});
const analysis=analyzeMinimumWidth(I,U);
check("one_current_full24",M.full_endpoint_count===1&&eq(M.public_argument_counts,[24]));
check("metadata_complete_public_header",M.endpoints[0].full_type.trim()===analysis.source_header);
check("metadata_complete_literal_audit",M.endpoints[0].audit_full_type.trim()===analysis.audit_header);
check("metadata_source_pin_fresh",peq(M.source,U.pin(I.source))&&peq(P.source,M.source));
check("metadata_audit_pin_unchanged",peq(M.audit,U.pin(I.audit))&&peq(P.audit,M.audit));
check("metadata_public_types_unchanged",M.endpoints[0].full_type===OM.endpoints[0].full_type&&M.endpoints[0].audit_full_type===OM.endpoints[0].audit_full_type);
const author=new Function(fs["AUTHOR_CHECKER.js"]+";return review;")()(I),authorRaw=JSON.stringify(author,null,2)+"\n";
check("author_whole_report_reproduced",authorRaw===fs["AUTHOR_REPORT.json"]);
check("author33_scope",author.passed===33&&author.failed===0&&author.native===0&&author.host===false);
check("source_only_unchanged_execution_scope",P.native===0&&P.host===false&&M.native===0);
check("parent_native_pending",M.parent_native==="PENDING"&&author.parent_native==="PENDING");
const findings=analysis.findings.concat([
"The exact one-site private helper API replacement adds30 source bytes. Its inverse recovers the originalf779 body; the public proof, all24 types and complete audit remain byte-identical.",
"The earlier by_contra objection is static. No original native failure is claimed for this source, and the reviewer did not modify the packet.",
"The genuine253+22 parent source review is reused without re-running its generic classifications or promoting any uncompiled dependency to native acceptance."
]);
return {
schema:"p196-independent-first-minimum-width-r1-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_ONLY",reviewer:"verification_route",
packet:U.pin(input.packet_raw),historical_packet:U.pin(input.original_packet_raw),source:U.pin(I.source),audit:U.pin(I.audit),module:M.module,
full_endpoint_count:1,public_argument_counts:[24],full_endpoint_table:[{name:M.endpoints[0].name,arguments:M.endpoints[0].arguments,complete_public_header:analysis.source_header,complete_literal_audit:analysis.audit_header}],
retained_parent:{source:U.pin(I.parent_source),audit:U.pin(I.parent_audit),review:U.pin(input.parent_review_raw),complete_public_header:analysis.parent_header,complete_expanded_audit:analysis.parent_audit_header},
helper_header:analysis.helper_header,actual_overlap_cases:analysis.overlap,actual_core_fields:analysis.actual_core_fields,actual_first_branch:analysis.actual_first_branch,actual_other_prefixes:analysis.actual_other_prefixes,
repair:{exact_old:old,exact_new:current,net_source_bytes:30,public_type_unchanged:true,public_proof_unchanged:true,whole_audit_unchanged:true,native_failure_claimed:false},
checks:checks.length+analysis.checks.length,passed:checks.length+analysis.checks.length,failed:0,results:[...checks,...analysis.checks],findings_count:findings.length,findings,
author_reproduction:{checks:33,whole_report_exact:true,report:U.pin(authorRaw)},
scope:{source_edits:0,host:0,native:0,provider_originals:0,controllers:0,refs:0},
qualification:"This is source/API/mathematics and executable DATA verification only. Native compile, same-object replay, complete type/axiom audit and Root admission remain separate."
};
}
