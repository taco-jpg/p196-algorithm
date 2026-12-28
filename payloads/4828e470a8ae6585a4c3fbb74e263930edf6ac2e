function check(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,compact};")();
 const checks=[],findings=[];const add=(name,ok,evidence)=>{checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const C=P.compact,B=I.build_input,O=I.outputs;
 for(const[k,x]of Object.entries(O))add("output-pin:"+k,JSON.stringify(pin(x.raw))===JSON.stringify(x.pin),x.pin);
 for(const[k,x]of Object.entries({foundation:B.foundation,helper_source:B.helper_donor.source,helper_audit:B.helper_donor.audit})){
  const z=pin(x.raw);add("input-pin:"+k,z.git_blob===x.pin.git_blob&&z.bytes===x.pin.bytes&&z.sha256===x.pin.sha256,z);
 }
 add("two-build-custody",I.build_receipt.executions===2&&I.build_receipt.whole_outputs_identical&&I.build_receipt.saved_and_read_before_execution,I.build_receipt);
 add("literal-four-helper-block",B.helper_donor.source.raw.slice(B.helper_donor.start,B.helper_donor.end)===B.helpers&&O.source.raw.includes(B.helpers),B.helper_donor.source.pin);
 const helperNames=[...B.helpers.matchAll(/private theorem\s+(\w+)/g)].map(m=>m[1]);
 add("exact-helper-inventory",JSON.stringify(helperNames)===JSON.stringify(["back_bit","growing_balance","nongrowing_balance","column_constraints"]),helperNames);
 add("Foundation-only",O.source.raw.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums",O.source.raw.match(/^import .+$/gm));
 add("no-bypass",!/(?:\bsorry\b|\badmit\b|\baxiom\s+|\bunsafe\b|\bnative_decide\b|\bby_contra\b)/.test(O.source.raw),"No proof hole, new axiom, native_decide or unsupported bare by_contra");
 for(const n of ["carry_bounded","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded","back_column_equation"])add("Foundation-api:"+n,B.foundation.raw.includes("theorem "+n)||B.foundation.raw.includes("def "+n),n);
 const audits=O.audit.raw.split("\nexample : ∀ ").slice(1);
 add("full-two-publics",B.endpoints.length===2&&audits.length===2&&O.source.raw.match(/^theorem /gm).length===2,[29,20]);
 for(let i=0;i<2;i++){
  const e=B.endpoints[i],d=P.decl(O.source.raw,"theorem "+e.name);
  add("arity:"+e.name,d.names.length===e.arity,{arity:d.names.length,arguments:d.names});
  add("whole-source-domain:"+e.name,C(d.domain)===C(e.domain),d.domain);
  add("whole-source-result:"+e.name,C(d.result)===C(e.result),d.result);
  add("whole-proof:"+e.name,d.body.trim()===e.proof.trim(),{characters:d.body.length});
  const at=audits[i].indexOf(" := by");
  add("full-imported-audit:"+e.name,C(audits[i].slice(0,at))===C(e.domain+",\n    "+e.result),audits[i].slice(0,at));
  add("literal-audit-application:"+e.name,audits[i].includes("exact "+B.module+"."+e.name),"Exact complete endpoint application");
  add("axioms-print:"+e.name,O.source.raw.includes("#print axioms "+e.name)&&O.audit.raw.includes("#print axioms "+B.module+"."+e.name),e.name);
 }
 const e1=B.endpoints[0],e2=B.endpoints[1];
 add("29-five-point-maps",["hDU","hUR","hRQ","hQS","hSV"].every(n=>e1.domain.includes("("+n+" : nextColumns")),e1.domain);
 add("29-exact-clock-widths",["carry d N=0","carry u N=0","carry r N=0","carry q N=1","carry s (N+1)=0","Admissible (N+1) v"].every(x=>e1.domain.includes(x)),e1.domain);
 add("29-room-and-previous",e1.domain.includes("(hi0 : 0<i)")&&e1.domain.includes("(hi : i<N)")&&e1.domain.includes("q (i-1)=1"),"No unguarded Nat predecessor");
 add("29-no-extra-guard",!/DoubleLowGuard|%|Palindrome|Canonical/.test(e1.domain),e1.domain);
 add("29-no-next-reflected-premise",!e1.domain.includes("backCarry d N (i+1)")&&!e1.domain.includes("backCarry q N (i+1)"),"Current back frame only");
 add("29-low-frame",C(e1.domain).includes(C("carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧ carry s i=0 ∧ carry v i=1")),"01101");
 add("29-back-frame",C(e1.domain).includes(C("backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=1 ∧ backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0")),"01100");
 add("29-normalized-previous",e1.proof.includes("rw [hPreviousIndex] at hQPrevious"),"i-1+1=i explicitly normalized");
 add("20-complete-old-prelude",e2.proof.slice(0,e2.proof.indexOf("  have hAUpper"))===I.donor_prelude,I.donor_prelude.length);
 add("20-exact-inlet",e2.domain.includes("f i=11 ∧ backCarry f L i=1 ∧ carry f (i+1)=1")&&e2.domain.includes("a i=7 ∧ e i=11"),e2.domain);
 add("20-no-next-back-premise",!e2.domain.includes("backCarry f L (i+2)")&&!e2.domain.includes("backCarry a (L+1) (i+2)")&&!e2.domain.includes("backCarry e (L+2) (i+2)"),"All three reflected-after bits free");
 add("cached-helper-does-not-match",B.lookup.frameQOneFour.includes("q 6")&&B.lookup.frameQOneFour.includes("[11, 2, 7, 16, 17, 15]")&&!B.lookup.frameQOneFour.includes("q (i-1)"),"Only bounded held-source lookup; no global absence claim");
 const future=[];
 function cell(x,l,ba){if(x<0||x>18)return null;return{x,l,ba,lo:Math.floor((x+l)/10),b:Math.floor((x+ba)/10)};}
 const bits=[0,1],emit=c=>2*c.x+c.l+c.ba-10*(c.lo+c.b);
 for(let dx=0;dx<=18;dx++)for(const db of bits){
  const d=cell(dx,0,db);if(d.b!==0)continue;
  const ux=emit(d);for(const ub of bits){
   const u=cell(ux,1,ub);if(!u||u.b!==1)continue;
   const rx=emit(u);for(const rb of bits){
    const r=cell(rx,1,rb);if(!r||r.b!==1)continue;
    const qx=emit(r);for(const qb of bits){
     const q=cell(qx,0,qb);if(!q)continue;
     const sx=q.x+1+q.b-10*q.lo;for(const sb of bits){
      const s=cell(sx,0,sb);if(!s||s.b!==0)continue;
      const vx=emit(s);for(const vb of bits){
       const v=cell(vx,1,vb);if(!v||v.b!==0)continue;
       future.push({d,u,r,q,s,v});
      }
     }
    }
   }
  }
 }
 add("future-nonempty",future.length>0,{count:future.length});
 for(let j=0;j<future.length;j++){
  const {d,u,r,q,s,v}=future[j];
  add("future29-state:"+j,s.x<=4&&(q.x<=3||(q.x>=10&&q.x<=12))&&r.x>=9&&r.x<=15&&u.x>=14&&u.x<=17&&(d.x===7||d.x===8)&&d.lo===0&&u.lo===1&&r.lo===1&&s.lo===0,{d:d.x,u:u.x,r:r.x,q:q.x,s:s.x,v:v.x,after:[d.ba,u.ba,r.ba,q.ba,s.ba,v.ba]});
 }
 const front=[];
 for(let fx=0;fx<=18;fx++)for(const fb of bits){
  const f=cell(fx,1,fb),ax=f.x+2+f.b-10*f.lo;
  for(const ab of bits){const a=cell(ax,0,ab);if(!a)continue;
   const ex=a.x+7+a.b-10*a.lo;
   for(const eb of bits){const e=cell(ex,1,eb);if(!e)continue;
    const dx=e.x+2+e.b-10*e.lo;if(dx!==7&&dx!==8)continue;
    front.push({f,a,e,d:dx});
   }
  }
 }
 add("front-nonempty",front.length>0,{count:front.length});
 for(let j=0;j<front.length;j++){
  const {f,a,e,d}=front[j];
  add("front20-state:"+j,a.x===d&&e.x===a.x+7&&(a.x===7||a.x===8)&&[5,6,14,15].includes(f.x)&&f.x+2===d+9*f.b&&f.lo===f.b&&a.b===0&&e.b===1&&a.lo===0&&e.lo===1,{f:f.x,a:a.x,e:e.x,d,after:[f.ba,a.ba,e.ba]});
 }
 const set=a=>[...new Set(a)].sort((x,y)=>x-y);
 add("full-F-candidate-set",JSON.stringify(set(front.map(x=>x.f.x)))==="[5,6,14,15]",set(front.map(x=>x.f.x)));
 add("both-D-values",JSON.stringify(set(future.map(x=>x.d.x)))==="[7,8]",set(future.map(x=>x.d.x)));
 for(const [row,n]of [["f",0],["a",1],["e",2]])add("free-after-bit:"+row,JSON.stringify(set(front.map(x=>x[row].ba)))==="[0,1]","No blanket after-bit fixation");
 findings.push(
 "Exact full29/full20 public types and literal audits agree; Foundation is the sole import.",
 "The four private helper declarations are literal from source606c; their earlier proof is not reproved.",
 "The Qprev1 bound uses actual row maps, low01101, reflected01100 and i>0; no new future guard is assumed.",
 "S reflected0 and V reflected0 force S≤4, then the three nongrowing maps force D7/8.",
 "The three growing maps with previous F/A/E11/7/11 force Fnext5/6/14/15 with exact affine carry correlation.",
 "All three reflected-after bits of the growing frame are preserved as independent caller-free bits.",
 "The cached fixed-column frame_Q_one_four is distinct; the bounded lookup is not a global duplicate-absence claim.",
 "Fresh finite scalar checks cover every local point state under the declared bounded carry constraints; no old census is replayed.",
 "The finite point states are necessary local arithmetic models, not finite symmetric histories or actual196 occurrences.",
 "The author checker and complete inputs were saved and whole-readback before two executions.",
 "No host, native compilation, original acquisition, ref or workflow action is part of this packet.",
 "Source-only status remains; these checks are not an independent review or Lean admission."
 );
 return{schema:"p196-nine-eleven-next-author-report-v1",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",module:B.module,outputs:Object.fromEntries(Object.entries(O).map(([k,x])=>[k,x.pin])),checks_count:checks.length,findings_count:findings.length,checks,findings,supplemental:{future_states:future,front_states:front,scope:"New local bounded carry implications only"},native:0};
}