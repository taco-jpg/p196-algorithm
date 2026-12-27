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
return function reviewZeroNineFrontier(i){
 const checks=[],findings=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
 const compact=s=>s.replace(/\s+/g,""),same=(a,b)=>compact(a)===compact(b);
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const bits=[0,1],o=i.outputs,si=i.source_input;
 const gn="residual_third_zero_nine_frontier",an="actual196_older_third_zero_nine_frontier";
 const g=X.signature(o.generic_source,gn),a=X.signature(o.actual_source,an),ga=X.signature(o.generic_audit,"",true),aa=X.signature(o.actual_audit,"",true);
 const pg=X.signature(si.generic_parent,"residual_third_column_seven"),pa=X.signature(si.actual_parent,"actual196_older_third_column_seven");
 const pga=X.signature(si.generic_parent_audit,"",true),paa=X.signature(si.actual_parent_audit,"",true);
 const gd=U.declarations(o.generic_source),ad=U.declarations(o.actual_source),pgd=U.declarations(si.generic_parent),pad=U.declarations(si.actual_parent);
 const pr=JSON.parse(i.parent_review_raw),pp=JSON.parse(i.parent_packet_raw);
 check("schema",i.schema==="p196-residual-third-zero-nine-frontier-author-input-v1",i.schema);
 const known={generic_parent:"33125dacccdaf4874dd1522b1428fbd35e5dc9d4",generic_parent_audit:"7b23bebb5c23a6ecddb73150f90b1e925e63c8ad",actual_parent:"6af78a2180f34a39240437cb235efde8675001a1",actual_parent_audit:"80aa7c402a329163cae811b965d073d76bf30b87"};
 for(const[k,v]of Object.entries(known))check("parent_identity_"+k,U.pin(si[k]).git_blob===v,U.pin(si[k]));
 check("foundation_identity",U.pin(i.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2",U.pin(i.foundation));
 check("parent_packet_identity",U.pin(i.parent_packet_raw).git_blob==="0a72db55990d3916fc5cb565f134dbf0f1a82566",U.pin(i.parent_packet_raw));
 check("parent_peer_identity",U.pin(i.parent_review_raw).git_blob==="c0d654a2bebf9e5157f1d50c0ff56b40fcd0e3f3",U.pin(i.parent_review_raw));
 check("parent_peer_scope",pr.passed===935&&pr.findings.length===24&&pr.qualification.native===0,{passed:pr.passed,findings:pr.findings.length,status:pr.status});
 for(const[k,p]of Object.entries(pr.source_pins)){
  const m={generic_source:"generic_parent",generic_audit:"generic_parent_audit",actual_source:"actual_parent",actual_audit:"actual_parent_audit"};
  check("parent_peer_binds_"+k,canon(p)===canon(U.pin(si[m[k]])),p);
 }
 check("constructor_identity",U.pin(i.source_builder).git_blob==="914e4d19ab7d77ae6ba12143241b0b279e652d78",U.pin(i.source_builder));
 check("constructor_input_identity",U.pin(JSON.stringify(si,null,2)+"\n").git_blob==="1dd96bcca76cada2daf8b6adafcbffc9d30c5854",U.pin(JSON.stringify(si,null,2)+"\n"));
 const built=new Function(i.source_builder)()(si);
 for(const k of Object.keys(o))check("complete_constructor_"+k,built[k]===o[k],U.pin(o[k]));
 check("generic_arguments",U.args(g.header,gn).length===26,U.args(g.header,gn));
 check("actual_arguments",U.args(a.header,an).length===24,U.args(a.header,an));
 check("generic_domain_exact",g.binders===pg.binders,"All original26 binders, including7<P, remain exact.");
 check("actual_domain_exact",a.binders===pa.binders,U.pin(a.binders));
 check("generic_audit_binders",ga.binders===g.binders,U.pin(ga.binders));
 check("actual_audit_binders",aa.binders===a.binders,U.pin(aa.binders));
 check("generic_parent_result_exact",X.strip(X.project(g.result,[1]))===X.strip(pg.result),U.pin(pg.result));
 check("actual_parent_result_exact",X.strip(X.project(a.result,[1]))===X.strip(pa.result),U.pin(pa.result));
 check("actual_audit_parent_exact",X.strip(X.project(aa.result,[1]))===X.strip(paa.result),U.pin(paa.result));
 for(const n of["ng_emission","low_bounds","back_bounds","ng_relation"])check("literal_generic_helper_"+n,gd[n].text===pgd[n].text,U.pin(gd[n].text));
 for(const n of["fourth_quadruple","fourth_x_last"])check("literal_actual_helper_"+n,ad[n].text===pad[n].text,U.pin(ad[n].text));
 for(const[k,s]of Object.entries(o).filter(([k])=>k.endsWith("_source")||k.endsWith("_audit"))){
  check("lexical_scopes_"+k,s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory"),"Both carry namespaces explicitly open.");
  check("autoimplicit_"+k,s.includes("set_option autoImplicit false"),true);
  check("no_trust_bypass_"+k,!/\b(?:sorry|admit|native_decide)\b|\baxiom\s+[A-Za-z_]/.test(s),true);
 }
 check("generic_import",o.generic_source.startsWith("import P196.Direct196Nongrowth.ResidualThirdColumnSeven\n"),true);
 check("actual_imports",o.actual_source.startsWith("import P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven\nimport P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier\n"),true);
 const metadata=JSON.parse(o.metadata);
 check("metadata_full2",metadata.modules.length===2&&metadata.modules[0].arguments.length===26&&metadata.modules[1].arguments.length===24,metadata.modules.map(m=>({module:m.module,arguments:m.arguments.length})));
 check("metadata_source_only",metadata.status==="SOURCE_ONLY_UNCOMPILED"&&metadata.new_native===0,metadata.status);
 for(const[k,ss,as,sig,au]of[["generic",o.generic_source,o.generic_audit,g,ga],["actual",o.actual_source,o.actual_audit,a,aa]]){
  const m=metadata.modules[k==="generic"?0:1];
  check("metadata_header_"+k,m.complete_public_header===sig.header,U.pin(sig.header));
  check("metadata_audit_"+k,m.complete_literal_audit===au.header,U.pin(au.header));
  check("metadata_pins_"+k,canon(m.source)===canon(U.pin(ss))&&canon(m.audit)===canon(U.pin(as)),{source:m.source,audit:m.audit});
 }
 const binders=(n,map)=>"("+X.subst(gd[n].body.trim(),map)+")";
 const exit=binders("ExitRows",{i:"(8+2*n)"});
 const pair="("+binders("NineStep",{i:"(8+2*k)",a:"2"})+" ∧\n"+binders("NineStep",{i:"((8+2*k)+1)",a:"7"})+")";
 const expanded=g.result.replace("ExitRows x w v s m P Q (8+2*n)",exit).replace("NinePair x w v s m P Q (8+2*k)",pair);
 check("generic_literal_audit_expansion",expanded===ga.result,U.pin(expanded));
 const amap={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q",n:"zeroCount",k:"zeroPair"};
 const oldLeaf=X.subst(pg.result,amap),oldALeaf=X.subst(pga.result,amap);
 const freshLeaf=X.subst(g.result,amap).replace(/\bExitRows\b/g,"ResidualThirdZeroNineFrontier.ExitRows").replace(/\bNinePair\b/g,"ResidualThirdZeroNineFrontier.NinePair");
 const freshAudit=X.subst(ga.result,amap);
 const extra=X.project(pa.result,[2]),extraA=X.project(paa.result,[2]);
 check("actual_replaces_one_guarded_leaf",extra.split(oldLeaf).length===2,1);
 check("actual_expanded_replaces_one_guarded_leaf",extraA.split(oldALeaf).length===2,1);
 check("actual_extra_exact",X.strip(X.project(a.result,[2]))===extra.replace(oldLeaf,"("+freshLeaf+")"),U.pin(freshLeaf));
 check("actual_audit_extra_exact",X.strip(X.project(aa.result,[2]))===extraA.replace(oldALeaf,"("+freshAudit+")"),U.pin(freshAudit));
 check("literal_audits_no_new_abbreviations",!/\b(?:ExitRows|NinePair|NineStep|Phase)\b/.test(o.generic_audit+o.actual_audit),true);
 check("fresh_actual_quantifier_names",a.result.includes("∃ zeroCount : Nat")&&a.result.includes("∀ zeroPair : Nat")&&!freshLeaf.includes("∃ n : Nat"),["zeroCount","zeroPair"]);
 let inverse=ad[an].body.replace("ActualElevenOlderThirdColumnSeven.actual196_older_third_column_seven","ActualElevenOlderThirdSeventhExclusion.actual196_older_third_seventh_exclusion").replace("hPairs, hXGrow, hQT, hClocks, hNT, hLT, hForbidden, hSurvives, _hColumnSeven⟩ := hExtra hM11","hPairs, hXGrow, hQT, hClocks, hNT, hLT, hForbidden, hSurvives⟩ := hExtra hM11").replace("exact ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier","exact ResidualThirdColumnSeven.residual_third_column_seven");
 check("actual_proof_three_span_inverse",inverse.trimEnd()===pad.actual196_older_third_column_seven.body.trimEnd(),U.pin(inverse.trimEnd()));
 check("actual_same_witnesses",ad[an].body.includes("refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,")&&ad[an].body.includes("refine ⟨x, T, hx, hT12"),true);
 check("actual_interior_from_retained_bound",ad[an].body.includes("T Q hxAdm hwAdm hvAdmQ hsAdmQ (by omega) hQT")&&ad[an].body.includes("hT12"),"12≤T supplies the original7<T; no new actual binder.");
 const foundationHeaders={};
 for(const n of["column_equation","back_column_equation","carry_bounded","backCarry_bounded","folded_emission_overflow","output_bounded"]){
  foundationHeaders[n]=X.signature(i.foundation,n).header;
  check("foundation_api_"+n,foundationHeaders[n].length>40,U.pin(foundationHeaders[n]));
 }
 check("previous_reflected_index",gd.phase_seven.body.includes("have hind : i-1+1 = i := by omega\n  rw [hind] at eprev")&&gd.phase_two.body.includes("have hind : i-1+1 = i := by omega\n  rw [hind] at eprev"),true);
 check("growing_reflected_index",gd.growing_emission_at.body.includes("have hind : L-i = L-1-(i-1) := by omega"),true);
 check("positive_index_guard",gd.growing_emission_at.header.includes("(hi0 : 0 < i)")&&gd.phase_seven.header.includes("(hi0 : 0 < i)"),true);
 const phaseFields=[];for(let z=1;z<=7;z++){const p=Array(z-1).fill(2).concat(1);phaseFields.push(X.project(gd.Phase.body,p));}phaseFields.push(X.project(gd.Phase.body,Array(7).fill(2)));
 check("phase_backW_projection",same(phaseFields[5],"backCarry w Q i = 1"),phaseFields[5]);
 check("nine_result_M_projection",same(X.project(gd.NineStep.body,[2,2,2,1]),"m i = 0"),X.project(gd.NineStep.body,[2,2,2,1]));
 check("finite_induction_api",gd.finite_frontier.body.includes("induction d using Nat.strongRecOn with\n    | ind d ih =>"),true);
 check("finite_measure",gd.finite_frontier.body.includes("have hDecrease : P-(j+2) < d := by omega"),true);
 check("finite_index_rewrite",gd.finite_frontier.body.includes("rw [hIndex] at hPhaseSeven hj2raw"),true);
 check("finite_prefix_shift",gd.finite_frontier.body.includes("have hShift : j+2*k = (j+2)+2*(k-1) := by omega"),true);
 check("finite_exit_record",gd.finite_frontier.header.includes("∃ n : Nat, i+2*n < P ∧ ExitRows"),true);
 check("finite_whole_pair_history",gd.finite_frontier.header.includes("∀ k : Nat, k < n → NinePair"),true);
 check("far_boundary_same_W",gd.following_room.body.includes("have hind : Q-P = 1 := by omega")&&gd.following_room.body.includes("rw [hind, hLow]"),true);
 check("outer_low_from_W0",gd[gn].body.includes("have hw0 : w 0 = 1 := (List.cons.inj hwp).1\n  have hLow : carry w 1 = 0 := by simp [carry, hw0]"),true);
 check("initial_actual_state",gd[gn].body.includes("hOld.2.2.2.1 hZero"),true);
 check("next_M_bound",g.result.includes("m 6 = 0 → m 8 ≤ 4"),true);
 check("initial_interior_derived",gd[gn].body.includes("simpa only [Nat.reduceAdd] using following_room w P Q 7 hwidth hLow hroom hbw8")&&gd[gn].body.split("(by decide) hInterior hxg").length===3,"The original7<P premise is retained; actual carry fields derive8<P.");
 check("free_M_back6",!X.project(g.result,[2]).includes("backCarry m")&&!gd.phase_seven.text.includes("backCarry m")&&!gd.phase_two.text.includes("backCarry m"),true);
 check("not_false_conclusion",!/\bFalse\b/.test(X.project(g.result,[2])),"Finite exit, not branch exclusion.");
 const raw=new Function(i.local_data_program)()(i.local_data_input),saved=JSON.parse(i.local_data_raw);
 check("local_producer_identity",U.pin(i.local_data_program).git_blob==="17a8fa213e81a6c06b125eeba201162cdab28b1b",U.pin(i.local_data_program));
 check("local_input_identity",U.pin(JSON.stringify(i.local_data_input,null,2)+"\n").git_blob==="a11a6fcbc350d47426a37c9c586cd4b55fa191e1",U.pin(JSON.stringify(i.local_data_input,null,2)+"\n"));
 check("local_complete_reproduction",JSON.stringify(raw,null,2)+"\n"===i.local_data_raw,U.pin(i.local_data_raw));
 function independently(base){
  const rows=[];
  for(const p of bits)for(const b of bits)for(let x=0;x<=18;x++)for(const xb of bits)for(const xl of bits){
   const previous=base+9*p,previousOutput=previous+b-10*p,ox=x+p-10*xl,bx=x+xb-10*b;
   if([previousOutput,ox,bx].some(n=>n<0||n>9))continue;
   const w=ox+previousOutput;if(w>18)continue;
   for(const wl of bits)for(const wb of bits){
    const ow=w-10*wl,bw=w+wb-10;if([ow,bw].some(n=>n<0||n>9))continue;
    const v=ow+bw;if(v>18)continue;
    for(const vl of bits)for(const vb of bits){
     const ov=v-10*vl,bv=v+vb-10;if([ov,bv].some(n=>n<0||n>9))continue;
     const s=ov+bv;if(s>18)continue;
     for(const sl of bits)for(const sb of bits){
      const os=s+1-10*sl,bs=s+sb-10;if([os,bs].some(n=>n<0||n>9))continue;
      const m=os+bs;
      rows.push({phase:base===7?"phase7":"phase2",base,previous_X:previous,previous_back_X:p,low_X:p,back_X:b,X:x,W:w,V:v,S:s,M:m,next_low:{X:xl,W:wl,V:vl,S:sl},next_back:{X:xb,W:wb,V:vb,S:sb}});
     }
    }
   }
  }
  return rows;
 }
 const independent={phase7:independently(7),phase2:independently(2)};
 for(const phase of["phase7","phase2"]){
  check("independent_balance_completeness_"+phase,canon(independent[phase].map(canon).sort())===canon(saved[phase].map(canon).sort()),{rows:independent[phase].length,method:"enumerate actual output equations and carry bits; no division-form producer reuse"});
  for(let n=0;n<saved[phase].length;n++){
   const r=saved[phase][n],p=r.previous_back_X,b=r.back_X,nb=r.next_back,nl=r.next_low;
   check(phase+"_row_"+n+"_X",r.previous_X===r.base+9*p&&r.low_X===p&&r.X+nb.X-10*b>=0&&r.X+nb.X-10*b<=9&&r.X+p-10*nl.X>=0&&r.X+p-10*nl.X<=9,{X:r.X,low:p,back:b,nextLow:nl.X,nextBack:nb.X});
   check(phase+"_row_"+n+"_growth",r.W===(r.X+p-10*nl.X)+(r.previous_X+b-10*p),{W:r.W});
   check(phase+"_row_"+n+"_W",r.V+10*(nl.W+1)===2*r.W+nb.W,{W:r.W,V:r.V,nextLow:nl.W,nextBack:nb.W});
   check(phase+"_row_"+n+"_V",r.S+10*(nl.V+1)===2*r.V+nb.V,{V:r.V,S:r.S,nextLow:nl.V,nextBack:nb.V});
   check(phase+"_row_"+n+"_S",r.M+10*(nl.S+1)===2*r.S+1+nb.S,{S:r.S,M:r.M,nextLow:nl.S,nextBack:nb.S});
   const nine=r.W===9&&r.V===9&&r.S===9&&r.M===0&&r.X===(r.base===7?2:7)+9*b&&nl.X===b&&nl.W===0&&nl.V===0&&nl.S===1&&nb.W===1&&nb.V===1&&nb.S===1;
   const ex14=r.W===14&&r.V===9&&r.S===9&&r.M===0&&r.X===7+9*b&&nl.X===b&&nl.W===1&&nl.V===0&&nl.S===1&&nb.W===1&&nb.V===1&&nb.S===1;
   const port17=r.W===17&&r.X===9&&p===0&&b===1&&nb.X===1&&nl.X===0&&nl.W===1&&nl.V===1&&nl.S===1;
   const ex170=port17&&r.V===14&&r.S===9&&r.M===0&&nb.W===0&&nb.V===1&&nb.S===1;
   const ex17p=port17&&r.V===15&&r.S===10+nb.V&&r.M===1+2*nb.V+nb.S&&nb.W===1&&r.M>=1&&r.M<=4;
   check(phase+"_row_"+n+"_complete_public_frame",phase==="phase2"?nine:nine||ex14||ex170||ex17p,{classification:nine?"nine":ex14?"exit14":ex170?"exit17_zero":"exit17_positive"});
   check(phase+"_row_"+n+"_M_bound",r.M<=4,r.M);
  }
 }
 check("exact_local_counts",saved.counts.phase7===21&&saved.counts.phase2===8&&canon(saved.counts.groups)===canon({nine:8,exit14:8,exit17_zero:1,exit17_positive:4}),saved.counts);
 check("valid_zero_non_nine_exit",saved.phase7.some(r=>r.W===14&&r.M===0),"W14/V9/S9/M0 remains possible locally.");
 check("valid_positive_exit",saved.phase7.some(r=>r.W===17&&r.M>0),"W17/V15/S10-or11/M1..4 remains possible locally.");
 check("initial_four_free_X_ports",i.local_data_input.initial_rows.length===4&&new Set(i.local_data_input.initial_rows.map(r=>r.six.back7.X+":"+r.back8.X)).size===4,4);
 check("no_actual_word_assertion",saved.qualification.full_words===false&&saved.qualification.actual196_realization===false,saved.qualification);
 findings.push(
  "This is an author source/API/DATA review, not independent approval or native Lean verification.",
  "The existing group3 full26/full24 source and its independent935+24 review are reused without rerunning the old775 or935 suites.",
  "All original actual24 binders and the complete previous actual conclusion are retained byte-for-byte.",
  "Both original generic26 and actual24 domains remain exact. UnderM6=0, backW8=1 and lowW1=0 derive the stronger8<P internally.",
  "The four original X carry-port choices and the valid X6=11/W6=1/M6=0 branch remain intact.",
  "The initial phase at8 follows exactly from the retained M6=0 conclusion; no new carry hypothesis is introduced.",
  "The growing X→W output uses the previous reflected column, while W→V→S→M use same-index nongrowing outputs.",
  "Two distinct complete enumerations agree on21 phase7 and8 phase2 states; these are local carry states, not finite-word or actual196 models.",
  "Phase7 permits nine, exit14, exit17-zero and exit17-positive cases, with every actual low/reflected carry shown in the public result.",
  "Phase2 is forced to a nine row with the opposite X base; two nine steps restore phase7.",
  "M8≤4 follows under the inherited M6=0 antecedent.",
  "W0=1 fixes carryW1=0; Q=P+1 identifies backW(P) with that same actual low carry.",
  "Each nine step requires backW(i+1)=1, so it cannot terminate at X's final boundary.",
  "Nat.strongRecOn uses P−i; a continuing pair advances exactly two columns and strictly decreases that measure.",
  "The finite result returns the first selected exit of this induction and complete NinePair records for every earlier pair.",
  "The public and imported audit statements are fully expanded, including all fresh exit and pair predicates.",
  "The actual wrapper returns the same J/K/M/S/V/W/X witnesses and modifies only one guarded result leaf.",
  "No M-back6 value, forward M→K→J port, extra future-column premise, broad inverse graph, or fixed15 native-scope expansion is used.",
  "Exit14 and exit17-zero still have M=0; the result is a necessary finite frontier, not an all-width contradiction."
 );
 return{schema:"p196-residual-third-zero-nine-frontier-author-review-v1",status:"PASS_AUTHOR_SOURCE_API_DATA_NATIVE_PENDING",passed:checks.length,findings,checks,source_and_audit_pins:Object.fromEntries(Object.entries(o).map(([k,v])=>[k,U.pin(v)])),parent:{packet:U.pin(i.parent_packet_raw),review:U.pin(i.parent_review_raw),passed:935,findings:24,reused_without_rerun:true},new_local_data:{report:U.pin(i.local_data_raw),counts:saved.counts,independent_equation_enumeration:true},copied_helpers:{generic:["ng_emission","low_bounds","back_bounds","ng_relation"].map(n=>({name:n,pin:U.pin(gd[n].text)})),actual:["fourth_quadruple","fourth_x_last"].map(n=>({name:n,pin:U.pin(ad[n].text)}))},foundation_headers:foundationHeaders,history:i.history,qualification:{author_only:true,independent_review:false,source_only:true,native:0,host:0,provider_original:0,ref:0,admission:false,no_full_word_realizability:true,no_whole_group_exclusion:true,free_M_back6:true,fixed15_unchanged:true}};
};