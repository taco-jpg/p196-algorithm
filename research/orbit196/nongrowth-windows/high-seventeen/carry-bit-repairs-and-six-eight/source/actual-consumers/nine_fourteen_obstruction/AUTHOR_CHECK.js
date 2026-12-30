"use strict";
function check(A){
 const H=new Function(A.build_input.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(A.build_input.parser+";return{decl,compact};")();
 const checks=[],findings=[];
 const ok=(name,test,details)=>{if(!test)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const samePin=(raw,p)=>{const q=pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 const I=A.build_input,S=A.outputs.source.raw,T=A.outputs.audit.raw;
 for(const [name,obj]of Object.entries(A.outputs))ok("whole-output-pin-"+name,samePin(obj.raw,obj.pin));
 ok("whole-foundation-pin",samePin(I.foundation.raw,I.foundation.pin));
 ok("literal-reviewed-helper-donor",I.helper_donor.source.raw.slice(I.helper_donor.start,I.helper_donor.end)===I.helpers);
 ok("source-literal-helper-block",S.includes(I.helpers));
 ok("sole-Foundation-import",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ok("no-unchecked-proof-command",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(S));
 ok("no-bare-by-contra",!S.includes("by_contra"));
 ok("complete-namespace",S.includes("namespace "+I.module)&&S.trimEnd().endsWith("end "+I.module));
 for(const name of ["carry_bounded","column_equation","back_column_equation","output_bounded","next_column_overflow_interior","next_column_no_overflow"])
   ok("Foundation-public-API-"+name,new RegExp("(?:theorem|def) "+name+"(?:\\s|\\()").test(I.foundation.raw));
 for(const e of I.endpoints){
  const d=P.decl(S,"theorem "+e.name);
  ok("full-arity-"+e.name,d.names.length===e.arity,{arity:d.names.length,arguments:d.names});
  ok("literal-domain-"+e.name,P.compact(d.domain)===P.compact(e.domain));
  ok("literal-result-"+e.name,P.compact(d.result)===P.compact(e.result));
  ok("literal-proof-"+e.name,S.includes("theorem "+e.name+"\n    "+e.domain+" :\n    "+e.result+" := "+e.proof));
  const audit="example : ∀ "+e.domain+",\n    "+e.result+" := by\n  exact "+I.module+"."+e.name;
  ok("expanded-entire-audit-"+e.name,T.includes(audit));
  ok("source-axioms-"+e.name,S.includes("#print axioms "+e.name));
  ok("audit-axioms-"+e.name,T.includes("#print axioms "+I.module+"."+e.name));
 }
 const first=I.endpoints[0],second=I.endpoints[1];
 ok("first-complete-old-low-frame",first.domain.includes("carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=1"));
 ok("first-complete-old-back-frame",first.domain.includes("backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧\n      backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1"));
 ok("both-previous-M-phases-in-domain",first.domain.includes("m (i-1)=8 ∨ m (i-1)=17"));
 ok("no-F-value-premise-in-first",!first.domain.includes("hF :")&&!first.domain.includes("f i="));
 ok("forward-zero-is-explicit",second.domain.endsWith("(hFZero : f i=0)"));
 ok("previous-DUR-low-frame-explicit",second.domain.includes("carry d (i-1)=0 ∧ carry u (i-1)=1 ∧ carry r (i-1)=1"));
 ok("previous-Q-one-explicit",second.domain.includes("q (i-2)=1"));
 ok("no-future-guard-premise",!first.domain.includes("Guard")&&!second.domain.includes("Guard"));
 ok("both-subtraction-normalizations",second.proof.includes("i-1-1=i-2")&&second.proof.includes("i-2+1=i-1"));
 const bit=x=>x===0||x===1;
 const valid=c=>Number.isInteger(c.x)&&0<=c.x&&c.x<=18&&["l","b","lo","ba"].every(k=>bit(c[k]))&&c.lo===Math.floor((c.x+c.l)/10)&&c.b===Math.floor((c.x+c.ba)/10);
 const cells=(x,l,b)=>{const out=[];if(x<0||x>18||!Number.isInteger(x))return out;for(let ba=0;ba<=1;ba++){const z={x,l,b,lo:Math.floor((x+l)/10),ba};if(valid(z))out.push(z);}return out;};
 const any=(x,l)=>[0,1].flatMap(b=>cells(x,l,b));
 const ng=c=>2*c.x+c.l+c.ba-10*(c.lo+c.b);
 const grow=(c,p)=>c.x+p.x+c.l+c.b-10*(c.lo+p.b);
 const firstStates=[];
 let firstCandidates=0;
 for(const prev of [8,17])for(const m of [0,1].flatMap(b=>Array.from({length:19},(_,x)=>cells(x,prev===8?0:1,b)).flat())){
  const old={x:prev,b:prev===8?0:1};
  for(const k of cells(grow(m,old),0,0))
  for(const j of cells(ng(k),1,1))
  for(const c of cells(ng(j),1,0))
  for(const b of cells(ng(c),1,1)){
   firstCandidates++;const f=ng(b);
   const state={prev,m,k,j,c,b,f};firstStates.push(state);
   ok("complete-first-contract-"+firstCandidates,
    prev===17&&m.x===9&&k.x===7&&j.x===14&&c.x===9&&b.x===9&&f===0&&
    m.l===1&&m.lo===1&&m.b===0&&k.lo===0&&j.lo===1&&c.lo===1&&b.lo===1&&
    k.ba===0&&j.ba===0&&c.ba===0&&b.ba===1,state);
  }
 }
 ok("first-contract-nonvacuous",firstStates.length>0,{count:firstStates.length});
 const early=[];
 for(let x=0;x<=18;x++)for(const k of cells(x,0,0))
 for(const j of cells(ng(k),1,1))for(const c of cells(ng(j),1,0)){
  early.push({k,j,c});ok("K-upper-from-J-C-"+early.length,k.x<=7&&j.x<=14&&c.x<=9);
 }
 ok("early-upper-nonvacuous",early.length>0,{count:early.length});
 const secondStates=[];
 for(const fpL of [0,1])for(const fp of any(14,fpL))
 for(const apL of [0,1])for(const ap of any(7,apL))
 for(const epL of [0,1])for(const ep of any(14,epL))
 for(const dp of any(7,0))
 for(const f of cells(0,fp.lo,fp.ba))
 for(const a of cells(grow(f,fp),ap.lo,ap.ba))
 for(const e of cells(grow(a,ap),ep.lo,ep.ba))
 for(const d of cells(grow(e,ep),dp.lo,dp.ba))
 for(const uL of [0,1])for(const u of any(ng(d),uL))
 for(const rL of [0,1])for(const r of any(ng(u),rL)){
   // The preceding reflected carry is determined by its coefficient; its
   // reflected-after bit equals the current reflected carry.
   const ups=any(ng(dp),1).filter(z=>z.ba===u.b&&z.lo===u.l);
   for(const up of ups){
    const rps=any(ng(up),1).filter(z=>z.ba===r.b&&z.lo===r.l);
    for(const rp of rps)
    for(const qppL of [0,1])for(const qpp of any(1,qppL))
    for(const qp of any(ng(rp),qpp.lo).filter(z=>z.b===qpp.ba)){
      const sp=grow(qp,qpp);
      const state={previous:{f:fp,a:ap,e:ep,d:dp,u:up,r:rp,q:qp,qp:qpp},current:{f,a,e,d,u,r},S_previous:sp};
      secondStates.push(state);
      ok("complete-second-contract-"+secondStates.length,
       sp===3&&a.x===5&&e.x===12&&d.x===8&&u.x>=16&&u.x<=17&&r.x>=12&&
       d.b===0&&u.b===1&&r.b===1&&up.x===14&&rp.x===10&&qp.x===2);
    }
   }
 }
 ok("second-contract-nonvacuous",secondStates.length>0,{count:secondStates.length});
 const uniq=a=>[...new Set(a)].sort((a,b)=>a-b);
 findings.push(
 {id:"F1",text:"The first full28 theorem retains both previous8/17 alternatives and proves the previous17/current9 branch, followed by K/J/C/B/F=7/14/9/9/0."},
 {id:"F2",text:"The second full38 theorem retains all actual growth/nongrowth maps and derives precedingS=3 from currentF=0; it has no guard premise."},
 {id:"F3",text:"Every current and next reflected carry is bounded by the literal column_constraints helper; none is forced from an unrelated adjacent small coefficient."},
 {id:"F4",text:"The three new index equalities cover i-1+1, i-1-1, and i-2+1 before arithmetic steps."},
 {id:"F5",text:"All four helper bodies are literal copies of the previously source-reviewed606c donor; helper proofs and old report suites were not rerun."},
 {id:"F6",text:"The local column15 DATA suggested the obstruction, but neither Lean proof imports or decides the DATA."},
 {id:"F7",text:"The author computation enumerates only the two new scalar contracts, keeping every permitted reflected-after bit."},
 {id:"F8",text:"An actual attachment must supply the same older/future rows and SAME S14 guard; this generic source does not identify an arbitrary model with actual196."},
 {id:"F9",text:"Only the S14 guard is needed downstream, since coefficient3 violates DoubleLowGuard for every carry pair."},
 {id:"F10",text:"All declarations and expanded audit examples are source-only and uncompiled. This report is author checking, not independent or native verification."}
 );
 return {schema:"p196-nine-eleven-fourteen-author-report-v1",status:"AUTHOR_PASS_SOURCE_ONLY_UNCOMPILED",source:A.outputs.source.pin,audit:A.outputs.audit.pin,checks_count:checks.length,findings_count:findings.length,checks,findings,
 scalar_contracts:{first28:{complete:true,count:firstStates.length,states:firstStates,KJC_upper_states:early},second38:{complete:true,count:secondStates.length,projections:{S_previous:uniq(secondStates.map(z=>z.S_previous)),A:uniq(secondStates.map(z=>z.current.a.x)),E:uniq(secondStates.map(z=>z.current.e.x)),D:uniq(secondStates.map(z=>z.current.d.x)),U:uniq(secondStates.map(z=>z.current.u.x)),R:uniq(secondStates.map(z=>z.current.r.x))},states:secondStates}},
 authority_reused:I.helper_donor.source_authority,native:0,old_producer_replays:0};
}
