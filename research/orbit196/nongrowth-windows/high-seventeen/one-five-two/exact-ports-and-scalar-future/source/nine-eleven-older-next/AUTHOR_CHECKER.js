function check(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact};")(),C=P.compact;
 const checks=[],findings=[],add=(n,ok,e)=>{checks.push({name:n,pass:!!ok,evidence:e});if(!ok)throw Error(n);};
 const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};},B=I.build_input,O=I.outputs,e=B.endpoints[0];
 for(const[k,x]of Object.entries(O)){const p=pin(x.raw);add("output-pin:"+k,p.git_blob===x.pin.git_blob&&p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256,x.pin);}
 for(const[k,x]of Object.entries({foundation:B.foundation,donor:B.helper_donor.source})){const p=pin(x.raw);add("dependency-pin:"+k,p.git_blob===x.pin.git_blob&&p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256,x.pin);}
 add("created-before-build",I.build_receipt.genuinely_created_before_execution&&I.build_receipt.executions===2&&I.build_receipt.whole_outputs_identical,I.build_receipt);
 add("GET-pending-separate",I.build_receipt.full_GET_before_execution===false,"No remote readback claim during quota exhaustion");
 add("Foundation-only",O.source.raw.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums","One Foundation import");
 add("literal-four-helpers",O.source.raw.includes(B.helpers)&&B.helper_donor.source.raw.slice(B.helper_donor.start,B.helper_donor.end)===B.helpers,B.helper_donor.source.pin);
 add("no-bypass",!/(?:\bsorry\b|\badmit\b|\baxiom\s+|\bnative_decide\b|\bby_contra\b)/.test(O.source.raw),"No hole/axiom/native tactic");
 const d=P.decl(O.source.raw,"theorem "+e.name);
 add("full29",d.names.length===29,d.names);
 add("whole-domain",C(d.domain)===C(e.domain),d.domain);
 add("whole-result",C(d.result)===C(e.result),d.result);
 add("whole-proof",d.body.trim()===e.proof.trim(),e.proof.length);
 const audit=O.audit.raw.split("example : ∀ ")[1],at=audit.indexOf(" := by");
 add("full-literal-audit",C(audit.slice(0,at))===C(e.domain+",\n    "+e.result),audit.slice(0,at));
 add("exact-audit-application",audit.includes("exact "+B.module+"."+e.name)&&audit.includes("#print axioms "+B.module+"."+e.name),B.module+"."+e.name);
 add("sole-public",O.source.raw.match(/^theorem /gm).length===1,"No hidden second endpoint");
 for(const n of ["hMK","hKJ","hJC","hCB","hBF"])add("point-map:"+n,e.domain.includes("("+n+" : nextColumns"),n);
 add("retained-M-phases",C(e.domain).includes(C("(m (i-1)=1 ∨ m (i-1)=10) ∧ carry m i=backCarry m N (i-1)")),"Both previous phases and actual low/reflected relation");
 add("exact-low-ports",C(e.domain).includes(C("carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1")),"0101");
 add("exact-back-ports",C(e.domain).includes(C("backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1")),"0111");
 add("exact-interior-room",e.domain.includes("(hi0 : 0<i)")&&e.domain.includes("(hi : i<N)"),"The complete full29 domain above contains only these interior-room hypotheses.");
 add("no-guard-tail",!/DoubleLowGuard|Palindrome|Canonical|∀/.test(e.domain),"Five point maps only; no new guard, whole tail or canonical assumption");
 add("no-reflected-after-caller",!e.domain.includes("backCarry m N (i+1)")&&!e.domain.includes("backCarry k (N+1) (i+1)")&&!e.domain.includes("backCarry b (N+1) (i+1)"),"After ports are consequences, never extra callers");
 add("previous-normalization",e.proof.includes("rw [hPreviousIndex] at hMP"),"i-1+1=i");
 add("actual-growing-cancellation",e.proof.includes("k i+10*carry m (i+1)=m i+1+backCarry m N i"),"The exact matched offset is1");
 add("controlled-four-F-split",e.proof.includes("rcases hF with hFive | hSix | hFourteen | hFifteen"),"Only the four caller-supplied F alternatives");
 const bits=[0,1],cell=(x,l,ba)=>x<0||x>18?null:{x,l,ba,lo:Math.floor((x+l)/10),b:Math.floor((x+ba)/10)};
 const ng=t=>(t.x+t.l)%10+(t.x+t.ba)%10,states=[];
 for(const prev of [1,10])for(let mx=0;mx<=18;mx++)for(const mb of bits){
  const h=prev===1?0:1,m=cell(mx,h,mb),kx=(mx+h)%10+(prev+m.b)%10;
  if(Math.floor((prev+m.b)/10)!==h)continue;
  for(const kb of bits){const k=cell(kx,0,kb);if(!k||k.b!==0)continue;
   for(const jb of bits){const j=cell(ng(k),1,jb);if(!j||j.b!==1)continue;
    for(const cb of bits){const c=cell(ng(j),0,cb);if(!c||c.b!==1)continue;
     for(const bb of bits){const b=cell(ng(c),1,bb);if(!b||b.b!==1)continue;
      const f=ng(b);if(![5,6,14,15].includes(f))continue;
      states.push({prev,m,k,j,c,b,f});
     }
    }
   }
  }
 }
 add("local-models-nonempty",states.length>0,{count:states.length});
 for(let z=0;z<states.length;z++){
  const {m,k,j,c,b,f}=states[z];
  const low=m.lo===m.b&&k.lo===0&&j.lo===1&&c.lo===1&&b.lo===1;
  const small=[5,6].includes(f)&&k.x===8&&j.x===17&&c.x===16&&b.x===12&&[7,16].includes(m.x)&&k.ba===1&&j.ba===1&&c.ba===0&&f===5+b.ba;
  const fourteen=f===14&&k.x===9&&j.x===18&&c.x===18&&b.x===16&&[8,17].includes(m.x)&&k.ba===0&&j.ba===1&&c.ba===0&&b.ba===1;
  const fifteen=f===15&&k.x===9&&j.x===18&&c.x===18&&b.x===17&&[8,17].includes(m.x)&&k.ba===0&&j.ba===1&&c.ba===1&&b.ba===0;
  add("whole29-state:"+z,low&&(small||fourteen||fifteen),states[z]);
 }
 const set=a=>[...new Set(a)].sort((a,b)=>a-b);
 add("all-four-F-values",JSON.stringify(set(states.map(s=>s.f)))==="[5,6,14,15]",set(states.map(s=>s.f)));
 add("both-previous-M-phases",JSON.stringify(set(states.map(s=>s.prev)))==="[1,10]",set(states.map(s=>s.prev)));
 add("both-M-after-bits",JSON.stringify(set(states.map(s=>s.m.ba)))==="[0,1]",set(states.map(s=>s.m.ba)));
 for(const f of [5,6,14,15]){
  const ss=states.filter(s=>s.f===f),want=f<=6?[7,16]:[8,17];
  add("M-phases-for-F:"+f,JSON.stringify(set(ss.map(s=>s.m.x)))===JSON.stringify(want),set(ss.map(s=>s.m.x)));
  add("previous-phases-for-F:"+f,JSON.stringify(set(ss.map(s=>s.prev)))==="[1,10]",set(ss.map(s=>s.prev)));
 }
 findings.push(
 "Full29 and its complete literal audit have identical callers and conclusions.",
 "The Foundation primitive helper block is literal from606c; no supplier proof is rerun.",
 "The actual growing M equation cancels both retained Mprev1/10 phases to the same offset1 balance.",
 "Four actual nongrowing maps preserve all low0101/reflected0111 inlet correlations.",
 "Fnext5/6 gives K/J/C/B8/17/16/12 and M7/16, with exact reflected-after111 and free B bit.",
 "Fnext14 gives9/18/18/16, M8/17 and reflected-after0101.",
 "Fnext15 gives9/18/18/17, M8/17 and reflected-after0110.",
 "Both original M phases and both M reflected-after bits remain represented.",
 "Fresh bounded scalar checks cover every local actual-column state of this new implication, not an old graph/census.",
 "No finite symmetric history, actual196 occurrence, exclusion or complete branch contradiction is asserted.",
 "Code and complete inputs were genuinely created before two executions; Git GET remains explicitly pending.",
 "No host/native/original/ref action occurred; independent review is pending."
 );
 return{schema:"p196-nine-eleven-older-author-report-v1",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED_GIT_GET_PENDING",source:O.source.pin,audit:O.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,supplemental_local_states:states,native:0};
}