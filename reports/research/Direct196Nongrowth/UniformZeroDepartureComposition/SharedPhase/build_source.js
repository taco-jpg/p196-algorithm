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
return function buildSharedNineCycle(i){
 const base=i.base_outputs,d=U.declarations(base.generic_source),mod="P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier";
 const unique=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique span:"+a.slice(0,90));return s.replace(a,b);};
 const origExit=X.split(d.ExitRows.body,"∨");
 const generalized14=unique(X.strip(origExit[0]),"x i = 7 + 9 * backCarry x P i","x i = 14-a + 9 * backCarry x P i");
 const definitions="\ndef CyclePair (x w v s m : Nat → Nat) (P Q i a : Nat) : Prop :=\n  NineStep x w v s m P Q i (9-a) ∧\n  NineStep x w v s m P Q (i+1) a\n\n"+
 "def CycleExitRows (x w v s m : Nat → Nat) (P Q i a : Nat) : Prop :=\n  ("+generalized14+") ∨\n  (a = 7 ∧ ("+X.strip(origExit[1])+"))\n";
 let high=d.phase_seven.text;
 high=unique(high,"private theorem phase_seven","private theorem phase_high");
 high=unique(high,"(P Q i : Nat)","(P Q i a : Nat)");
 high=unique(high,"(hPhase : Phase x w v s P Q i 7)","(ha : a = 6 ∨ a = 7) (hPhase : Phase x w v s P Q i a)");
 high=unique(high,"NineStep x w v s m P Q i 2 ∨ ExitRows x w v s m P Q i","NineStep x w v s m P Q i (9-a) ∨ CycleExitRows x w v s m P Q i a");
 high=high.replaceAll("unfold ExitRows","unfold CycleExitRows");
 high=unique(high,"  · have hx9 : x i = 9 := by omega","  · have ha7 : a = 7 := by omega\n    have hx9 : x i = 9 := by omega");
 high=unique(high,"refine Or.inr ⟨h17, hx9, hxp0, hxi1, hxn1, hcx0, hcw1, hcv1, hcs1, ?_⟩","refine Or.inr ⟨ha7, h17, hx9, hxp0, hxi1, hxn1, hcx0, hcw1, hcv1, hcs1, ?_⟩");
 let low=d.phase_two.text;
 low=unique(low,"private theorem phase_two","private theorem phase_low");
 low=unique(low,"(P Q i : Nat)","(P Q i a : Nat)");
 low=unique(low,"(hPhase : Phase x w v s P Q i 2)","(ha : a = 2 ∨ a = 3) (hPhase : Phase x w v s P Q i a)");
 low=unique(low,"NineStep x w v s m P Q i 7","NineStep x w v s m P Q i (9-a)");
 low=unique(low,"have hUpper : w i ≤ 12 := by omega","have hUpper : w i ≤ 13 := by omega");
 const conversion="private theorem cycle_exit_seven (x w v s m : Nat → Nat) (P Q i : Nat)\n"+
 "    (h : CycleExitRows x w v s m P Q i 7) : ExitRows x w v s m P Q i := by\n"+
 "  rcases h with h14 | h17\n"+
 "  · exact Or.inl h14\n"+
 "  · exact Or.inr h17.2\n";
 const seven=d.phase_seven.header+" := by\n"+
 "  have h := phase_high x w v s m P Q i 7 hx hw hv hs hwidth hi0 hi\n"+
 "    hxg hwng hvng hsng hxw hwv hvs hsm (Or.inr rfl) hPhase\n"+
 "  rcases h with hNine | hExit\n"+
 "  · exact Or.inl hNine\n"+
 "  · exact Or.inr (cycle_exit_seven x w v s m P Q i hExit)\n";
 const two=d.phase_two.header+" := by\n"+
 "  exact phase_low x w v s m P Q i 2 hx hw hv hs hwidth hi0 hi\n"+
 "    hxg hwng hvng hsng hxw hwv hvs hsm (Or.inl rfl) hPhase\n";
 let finite=d.finite_frontier.text;
 finite=unique(finite,"private theorem finite_frontier","private theorem finite_cycle");
 finite=unique(finite,"(P Q i : Nat)","(P Q i a : Nat)");
 finite=unique(finite,"(hLow : carry w 1 = 0) (hPhase : Phase x w v s P Q i 7)","(ha : a = 6 ∨ a = 7)\n    (hLow : carry w 1 = 0) (hPhase : Phase x w v s P Q i a)");
 finite=finite.replaceAll("Phase x w v s P Q j 7","Phase x w v s P Q j a");
 finite=finite.replaceAll("ExitRows x w v s m P Q (i+2*n)","CycleExitRows x w v s m P Q (i+2*n) a");
 finite=finite.replaceAll("ExitRows x w v s m P Q (j+2*n)","CycleExitRows x w v s m P Q (j+2*n) a");
 finite=finite.replaceAll("NinePair x w v s m P Q (i+2*k)","CyclePair x w v s m P Q (i+2*k) a");
 finite=finite.replaceAll("NinePair x w v s m P Q (j+2*k)","CyclePair x w v s m P Q (j+2*k) a");
 finite=finite.replaceAll("NinePair x w v s m P Q j","CyclePair x w v s m P Q j a");
 finite=unique(finite,"phase_seven x w v s m P Q j hx","phase_high x w v s m P Q j a hx");
 finite=unique(finite,"hxg hwng hvng hsng hxw hwv hvs hsm hFrame","hxg hwng hvng hsng hxw hwv hvs hsm ha hFrame");
 finite=unique(finite,"nine_step_phase x w v s m P Q j 2 hNine","nine_step_phase x w v s m P Q j (9-a) hNine");
 finite=unique(finite,"phase_two x w v s m P Q (j+1) hx","phase_low x w v s m P Q (j+1) (9-a) hx");
 finite=unique(finite,"(by omega) hj1 hxg hwng hvng hsng hxw hwv hvs hsm hPhaseTwo","(by omega) hj1 hxg hwng hvng hsng hxw hwv hvs hsm (by omega) hPhaseTwo");
 finite=unique(finite,"        have hPhaseSeven := nine_step_phase x w v s m P Q (j+1) 7 hSecond","        have hBaseReturn : 9-(9-a) = a := by omega\n        rw [hBaseReturn] at hSecond\n        have hPhaseSeven := nine_step_phase x w v s m P Q (j+1) a hSecond");
 const oldFinite=d.finite_frontier.header+" := by\n"+
 "  obtain ⟨n, hn, he, hPast⟩ :=\n"+
 "    finite_cycle x w v s m P Q i 7 hx hw hv hs hwidth hi0 hi\n"+
 "      hxg hwng hvng hsng hxw hwv hvs hsm (Or.inr rfl) hLow hPhase\n"+
 "  refine ⟨n, hn, cycle_exit_seven x w v s m P Q (i+2*n) he, ?_⟩\n"+
 "  intro k hk\n"+
 "  exact hPast k hk\n";
 const publicName="residual_third_six_seven_nine_frontier";
 const publicHeader="theorem "+publicName+"\n"+
 "    (x w v s m : Nat → Nat) (P Q i a : Nat)\n"+
 "    (hx : Admissible P x) (hw : Admissible Q w)\n"+
 "    (hv : Admissible Q v) (hs : Admissible Q s)\n"+
 "    (hwidth : Q = P+1) (hi0 : 0 < i) (hBefore : i-1 < P)\n"+
 "    (hxg : carry x P = 1) (hwng : carry w Q = 0)\n"+
 "    (hvng : carry v Q = 0) (hsng : carry s Q = 0)\n"+
 "    (hxw : ∀ j, j < P → nextColumns x P j = w j)\n"+
 "    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)\n"+
 "    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)\n"+
 "    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)\n"+
 "    (hW0 : w 0 = 1) (ha : a = 6 ∨ a = 7)\n"+
 "    (hFrame : "+d.Phase.body.trim()+") :\n"+
 "    m i ≤ 4 ∧ ∃ n : Nat, i+2*n < P ∧ CycleExitRows x w v s m P Q (i+2*n) a ∧\n"+
 "      ∀ k : Nat, k < n → CyclePair x w v s m P Q (i+2*k) a";
 const publicProof=" := by\n"+
 "  have hPhase : Phase x w v s P Q i a := hFrame\n"+
 "  have hLow : carry w 1 = 0 := by simp [carry, hW0]\n"+
 "  have hIndex : i-1+1 = i := by omega\n"+
 "  have hBack : backCarry w Q (i-1+1) = 1 := by\n"+
 "    simpa only [hIndex] using hFrame.2.2.2.2.2.1\n"+
 "  have hi : i < P := by\n"+
 "    have hRoom := following_room w P Q (i-1) hwidth hLow hBefore hBack\n"+
 "    simpa only [hIndex] using hRoom\n"+
 "  have hStep := phase_high x w v s m P Q i a hx hw hv hs hwidth hi0 hi\n"+
 "    hxg hwng hvng hsng hxw hwv hvs hsm ha hPhase\n"+
 "  have hBound : m i ≤ 4 := by\n"+
 "    rcases hStep with hNine | hExit\n"+
 "    · have hm0 : m i = 0 := hNine.2.2.2.1\n"+
 "      omega\n"+
 "    · rcases hExit with h14 | h17\n"+
 "      · have hm0 : m i = 0 := h14.2.2.2.1\n"+
 "        omega\n"+
 "      · rcases h17.2 with ⟨_hw, _hx, _hprev, _hback, _hbackNext,\n"+
 "          _hlowX, _hlowW, _hlowV, _hlowS, hValues⟩\n"+
 "        rcases hValues with h14 | h15\n"+
 "        · have hm0 : m i = 0 := h14.2.2.1\n"+
 "          omega\n"+
 "        · exact h15.2.2.2.2.2\n"+
 "  exact ⟨hBound, finite_cycle x w v s m P Q i a hx hw hv hs hwidth hi0 hi\n"+
 "    hxg hwng hvng hsng hxw hwv hvs hsm ha hLow hPhase⟩\n";
 let source=base.generic_source;
 source=unique(source,d.ExitRows.text,d.ExitRows.text+definitions);
 source=unique(source,d.phase_seven.text,high+"\n"+low+"\n"+conversion+"\n"+seven);
 source=unique(source,d.phase_two.text,two);
 source=unique(source,d.finite_frontier.text,finite+"\n"+oldFinite);
 source=unique(source,"#print axioms residual_third_zero_nine_frontier\nend "+mod,publicHeader+publicProof+"\n#print axioms residual_third_zero_nine_frontier\n#print axioms "+publicName+"\nend "+mod);
 const ds=U.declarations(source),sig=X.signature(source,publicName),args=U.args(sig.header,publicName);
 const expandedExit="("+X.subst(ds.CycleExitRows.body.trim(),{i:"(i+2*n)"})+")";
 const ns=(at,a)=>"("+X.subst(ds.NineStep.body.trim(),{i:at,a})+")";
 const expandedPair="("+ns("(i+2*k)","(9-a)")+" ∧\n"+ns("((i+2*k)+1)","a")+")";
 let result=unique(sig.result,"CycleExitRows x w v s m P Q (i+2*n) a",expandedExit);
 result=unique(result,"CyclePair x w v s m P Q (i+2*k) a",expandedPair);
 const audit=base.generic_audit+"\n#check @"+mod+"."+publicName+"\n#print "+mod+"."+publicName+"\n#print axioms "+mod+"."+publicName+"\n\nexample"+sig.binders+":\n    "+result+" :=\n  "+mod+"."+publicName+" "+args.join(" ")+"\n";
 const metadata={schema:"p196-shared-six-seven-nine-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",generic:{module:mod,source:U.pin(source),audit:U.pin(audit),full:2,endpoints:["residual_third_zero_nine_frontier",publicName].map(n=>({name:n,arguments:U.args(X.signature(source,n).header,n),complete_public_header:X.signature(source,n).header}))},actual:{module:"P196.Direct196Nongrowth.ActualElevenOlderThirdZeroNineFrontier",source:U.pin(base.actual_source),audit:U.pin(base.actual_audit),full:1,arguments:24,unchanged:true},base_packet:U.pin(i.base_packet),retention:{original26_header:true,original26_public_proof:true,original_generic_audit_complete_prefix:true,actual_source_audit:true},shared_induction:"one Nat.strongRecOn finite_cycle; original finite_frontier is an exact-interface specialization",new_native:0};
 return{generic_source:source,generic_audit:audit,actual_source:base.actual_source,actual_audit:base.actual_audit,metadata:JSON.stringify(metadata,null,2)+"\n"};
};