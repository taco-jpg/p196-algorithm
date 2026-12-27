"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(B.parser+";return {decl,compact,topAt,prop,spine};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=P.compact,checks=[];
 function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function balanced(s){const stack=[],pairs={")":"(","]":"[","}":"{"};for(const x of s){if("([{".includes(x))stack.push(x);if(")]}".includes(x)&&stack.pop()!==pairs[x])return false;}return stack.length===0;}
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(input.files))check("artifact-"+k,same(pin(x.raw),x.pin),x.pin);
 check("builder-custody",input.custody.builder.genuinely_created&&input.custody.builder.whole_readback&&input.custody.builder.saved_before_execution,input.custody.builder);
 check("complete-input-custody",input.custody.input.genuinely_created&&input.custody.input.whole_readback&&input.custody.input.saved_before_execution,input.custody.input);
 check("two-builds-whole-exact",input.two_builds_exact===true,"All six outputs, not just pins.");
 check("parent-author-report-pin",same(pin(input.parent_author.raw),input.parent_author.pin),input.parent_author.pin);
 const parentReview=JSON.parse(input.parent_author.raw);
 check("parent-author-count",parentReview.checks===481&&parentReview.findings_count===16,[parentReview.checks,parentReview.findings_count]);
 check("parent-status-not-promoted",B.provenance.parent_independent_status==="PENDING"&&B.provenance.parent_author[0]===481,B.provenance);
 const src=input.files.source.raw,audit=input.files.audit.raw,meta=JSON.parse(input.files.endpoints.raw),
  delta=JSON.parse(input.files.delta.raw),ledger=JSON.parse(input.files.ledger.raw),
  old=B.dependencies.parent_source.raw,oldAudit=B.dependencies.parent_audit.raw;
 const ending="\nend "+B.module+"\n",prefix=old.slice(0,-ending.length);
 check("parent-ending",old.endsWith(ending),ending);
 check("exact-source-prefix",src.startsWith(prefix),pin(prefix));
 check("exact-source-inverse",src.endsWith(ending)&&src.slice(0,prefix.length)+ending===old,"single block inserted before final namespace end");
 const insertion=src.slice(prefix.length,-ending.length);
 check("inserted-block-pin",same(pin(insertion),delta.inserted_source),delta.inserted_source);
 check("old-audit-literal-prefix",audit.startsWith(oldAudit),pin(oldAudit));
 check("whole-source-balanced",balanced(src),"all delimiters");
 check("whole-audit-balanced",balanced(audit),"all delimiters");
 check("no-placeholder-or-native-tactic",!/\b(?:sorry|admit|native_decide|axiom)\b|#eval|\bby_contra\b|\bsimp_all\b/.test(src),"ordinary proof-only source");
 check("imports-literal",same(src.split("\n").filter(x=>x.startsWith("import ")),B.imports.map(x=>"import "+x)),B.imports);
 check("audit-single-import",same(audit.split("\n").filter(x=>x.startsWith("import ")),["import "+B.module]),B.module);
 for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  check("option-"+s,src.includes("set_option "+s)&&audit.includes("set_option "+s),s);
 check("namespaces-and-scopes",src.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth"),"iterPairs/backCarry/guard scope");
 const names=["seven_thirteen_future_guard_restriction","seven_thirteen_future_guard_obstruction"];
 check("exact-two-public-endpoints",same(Array.from(src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),names),names);
 check("exact-two-imported-audits",(audit.match(/^example : /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2,"full2");
 check("metadata-full2",meta.full_endpoints===2&&same(meta.arguments,[5,5]),meta.arguments);
 const ds=names.map(n=>P.decl(src,"theorem "+n));
 const oldD=P.decl(old,"theorem "+names[0]);
 check("old-full-header-unchanged",ds[0].header===oldD.header,pin(oldD.header));
 check("old-complete-proof-unchanged",block(src,"theorem "+names[0])===block(old,"theorem "+names[0]),pin(block(old,"theorem "+names[0])));
 check("same-five-domain",ds[0].domain===ds[1].domain,ds[1].domain);
 for(let i=0;i<2;i++){
  const d=ds[i],m=meta.endpoints[i],full="∀ "+d.domain+", "+d.result;
  check("public-"+i+"-arity",same(d.names,["f","L","hf","hRoom","hPrefix"]),d.names);
  check("public-"+i+"-whole-type",full===m.complete_type&&d.header===m.header,m.complete_type);
  check("public-"+i+"-literal-audit",audit.includes("example : "+full+" := @"+B.module+"."+names[i]),pin(full));
  check("public-"+i+"-axiom-suffix",src.includes("#print axioms "+names[i])&&audit.includes("#print axioms "+B.module+"."+names[i]),names[i]);
 }
 check("new-header-exact",ds[1].header===B.header,B.header);
 check("new-proof-exact",block(src,"theorem "+names[1])===(B.header+" := "+B.proof).trim(),pin(B.proof));
 check("new-domain-no-guard",!ds[1].domain.includes("Guard")&&!ds[1].domain.includes("backCarry")&&!ds[1].domain.includes("Palindrome"),"both guards are conclusion-side");
 check("guard6-to-not-guard7",C(ds[1].result).includes("DoubleLowGuard(s6)(carrys6+carrys(L+4-1-6))(carryt6+carryt(L+4-1-6))→¬Direct196Nongrowth.DoubleLowGuard(s7)(carrys7+carrys(L+4-1-7))(carryt7+carryt(L+4-1-7))"),"exact actual reflected sums");
 for(const n of ["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"])
  check("retained-helper-"+n,block(src,"private theorem "+n)===block(old,"private theorem "+n),pin(block(old,"private theorem "+n)));
 for(const n of ["frame_F_thirteen","frame_A_three","frame_E_ten","frame_D_four","frame_U_five","frame_Q_one_four"])
  check("retained-frame-"+n,block(src,"private theorem "+n)===block(old,"private theorem "+n),pin(block(old,"private theorem "+n)));
 for(const n of ["carry_bounded","column_equation","admissible_next","iterPairs"])
  check("Foundation-public-"+n,new RegExp("(?:theorem|def) "+n+"(?:\\s|\\()").test(B.dependencies.Foundation.raw),B.dependencies.Foundation.pin.git_blob);
 check("literal-guard-definition",B.dependencies.Double.raw.includes("def DoubleLowGuard")&&B.dependencies.Double.raw.includes("a % 5 = 4")&&B.dependencies.Double.raw.includes("1 ≤ t"),B.dependencies.Double.pin.git_blob);
 const qb=P.decl(B.dependencies.zero8.raw,"theorem q_five_prefix_three_nongrowth");
 check("Q-five-public-arity",qb.names.length===5,qb.names);
 check("Q-five-complete-result-bound",qb.result.includes("carry")&&qb.result.includes("[11, 2, 7, 16, 17]")===false,qb.header);
 const frame=block(src,"private theorem frame_R_eleven_two_nines");
 check("R-frame-whole-extra-result",frame.includes(B.row.extraResult),B.row.extraResult);
 check("R-frame-minimum-width",frame.includes("(hL : 9 ≤ L)"),9);
 for(let i=0;i<9;i++){
  check("R-prefix-projection-"+i,frame.includes("xs["+i+"]?.getD 0")&&frame.includes("have hp"+i+" : q "+i+" = "+B.row.prefix[i]),B.row.prefix[i]);
  check("R-low-recurrence-"+i,frame.includes("change (q "+i+" + carry q "+i+") / 10 = "),i);
 }
 for(let i=0;i<7;i++)check("R-reflected-determined-"+i,frame.includes("have hb"+i+" : backCarry q L "+i+" = "+B.row.back[i]),B.row.back[i]);
 for(let i=0;i<6;i++){
  check("R-output-normalized-"+i,frame.includes("have hy"+i+" : nextColumns q L "+i+" = "+B.row.out[i])&&frame.includes("change nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+")"),B.row.out[i]);
 }
 for(const s of ["back_nine_step q L 7 hq","back_nine_step q L 8 hq","nextColumns q L 6 = 3 + backCarry q L 7","nextColumns q L 7 + 9 * backCarry q L 7 = 9","nextColumns q L 8 + 9 * backCarry q L 7 = 9"])
  check("R-two-nine-"+s,frame.includes(s),s);
 const point=block(src,"private theorem r_eleven_two_nines_guard");
 check("point-whole-body",point===(B.point_header+" := "+B.point_proof).trim(),pin(point));
 for(const s of [
  "frame_R_eleven_two_nines r N hr hRoom hPrefix",
  "frame_Q_one_four q N hQ (by omega) hQPrefix hQ6",
  "q_five_prefix_three_nongrowth",
  "by_cases hZero : backCarry r N 7=0",
  "have hS7 : s 7=12 ∨ s 7=13",
  "have hS6 : s 6=9",
  "have hS6 : s 6=10",
  "have hS7 : s 7=4",
  "have hS8 : s 8=0",
  "have hT6 : t 6=1",
  "have hT8 : t 8≤1",
  "have hTLow7 : carry t 7=0",
  "have hTBack8 : backCarry t (N+1) 8=0",
  "have hMirror : N+1-1-7=N+1-8",
  "rw [hS7,hSLow7,hSBack8,hTLow7,hTBack8] at hGuard"])
  check("point-site-"+s,point.includes(s),s);
 check("T-low-derived-with-binary-input",point.includes("carry_bounded t (N+1) hT.2.2.1 6 (by omega)")&&point.includes("change (t 6 + carry t 6) / 10=0"),"no extra T carry premise");
 check("T-back-derived-small",point.includes("back_small t (N+1) 8 hT (by omega) (by omega)"),"actual T8<=1");
 for(const s of [
  "seven_thirteen_future_guard_restriction f L hf hRoom hPrefix",
  "hParent.2.2.2.2.2 hGuard6","change backCarry u (L+3) 7=1",
  "change backCarry u (L+3) 8=1","change backCarry u (L+3) 9=1",
  "have hR6 : r 6=11","have hR7 : r 7=9","have hR8 : r 8=9",
  "have hRPrefix9","frame_R_eleven_two_nines r (L+3) hR",
  "have hSeven : iterPairs f L 7=(L+4,s)",
  "simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]",
  "r_eleven_two_nines_guard r (L+3) hR","rw [hSeven] at hGuard7",
  "exact hImpossible hGuard7"])
  check("public-map-"+s,ds[1].body.includes(s),s);
 check("unconditional-five-fields-retained",ds[1].body.includes("⟨hParent.1,hParent.2.1,hParent.2.2.1,hParent.2.2.2.1,hParent.2.2.2.2.1,?_⟩"),"width, admissibility and three clocks");
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 function actual(a,eta){
  const l=[0],b=Array(a.length+1).fill(0);b[a.length]=eta;
  for(const x of a)l.push(Math.floor((x+l[l.length-1])/10));
  for(let i=a.length-1;i>=0;i--)b[i]=Math.floor((a[i]+b[i+1])/10);
  const g=b[0],out=a.map((x,i)=>(x+l[i])%10+(g===0?(x+b[i+1])%10:i===0?1:(a[i-1]+b[i])%10));
  const nl=[0];for(const x of out)nl.push(Math.floor((x+nl[nl.length-1])/10));
  return{prefix:a,eta,low:l,back:b,clock:g,out,next_low:nl};
 }
 const rStates=[],qStates=[],zeroGuardStates=[],oneGuardStates=[];
 for(let deltaBit=0;deltaBit<2;deltaBit++){
  const r=actual([5,11,3,8,8,17,11,9,9],deltaBit);
  check("R-actual-low-"+deltaBit,same(r.low,ledger.frame.low),r.low);
  check("R-actual-back-prefix-"+deltaBit,same(r.back.slice(0,7),ledger.frame.back)&&r.back[7]===deltaBit&&r.back[8]===deltaBit,r.back);
  check("R-actual-Q-prefix-"+deltaBit,same(r.out.slice(0,6),ledger.frame.out)&&same(r.out.slice(6),[3+deltaBit,9-9*deltaBit,9-9*deltaBit]),r.out);
  check("R-actual-clock-"+deltaBit,r.clock===0,r.clock);
  rStates.push(r);
  for(let qBack9=0;qBack9<2;qBack9++){
   const q=actual(r.out,qBack9);
   check("Q-growing-clock-"+deltaBit+"-"+qBack9,q.clock===1,q.clock);
   check("S-prefix-"+deltaBit+"-"+qBack9,same(q.out.slice(0,6),[2,4,9,14,15,14]),q.out);
   check("S-low6-"+deltaBit+"-"+qBack9,q.next_low[6]===1,q.next_low);
   if(deltaBit===0){
    check("zero-S6-S7-"+qBack9,q.out[6]===9&&(q.out[7]===12||q.out[7]===13)&&q.next_low[7]===1,q.out.slice(6));
    for(let sb=0;sb<2;sb++)for(let tl=0;tl<2;tl++)for(let tb=0;tb<2;tb++){
     const rec={q_back9:qBack9,S7:q.out[7],S_low7:1,S_back8:sb,T_low7:tl,T_back8:tb,guard:guard(q.out[7],1+sb,tl+tb)};
     check("zero-guard-"+qBack9+sb+tl+tb,!rec.guard,rec);zeroGuardStates.push(rec);
    }
   }else{
    check("one-S6-S7-S8-"+qBack9,same(q.out.slice(6),[10,4,0])&&q.next_low[7]===1,q.out.slice(6));
    for(let sBack9=0;sBack9<2;sBack9++){
     const s=actual(q.out,sBack9);
     check("one-S-actual-carries-"+qBack9+"-"+sBack9,s.low[7]===1&&s.low[8]===0&&s.low[9]===0&&s.back[6]===1&&s.back[7]===0&&s.back[8]===0,s);
     check("one-T6-T8-"+qBack9+"-"+sBack9,s.clock===0&&s.out[6]===1&&s.out[8]===sBack9,s.out);
     for(let tLow6=0;tLow6<2;tLow6++)for(let tBack9=0;tBack9<2;tBack9++){
      const tl7=Math.floor((s.out[6]+tLow6)/10),tb8=Math.floor((s.out[8]+tBack9)/10);
      const rec={q_back9:qBack9,S_back9:sBack9,T_low6:tLow6,T_back9:tBack9,T6:s.out[6],T8:s.out[8],T_low7:tl7,T_back8:tb8,guard:guard(4,1,tl7+tb8)};
      check("one-guard-"+qBack9+sBack9+tLow6+tBack9,tl7===0&&tb8===0&&!rec.guard,rec);oneGuardStates.push(rec);
     }
    }
   }
   qStates.push({delta:deltaBit,...q});
  }
 }
 const u=actual([2,15,11,3,14,8,5,9,9],1);
 check("actual-U-to-R-correlated",u.clock===0&&u.back[7]===1&&u.back[8]===1&&u.back[9]===1&&same(u.out,[5,11,3,8,8,17,11,9,9]),u);
 check("ledger-delta-zero",same(ledger.delta_zero.Q6_7_8,[3,9,9])&&same(ledger.delta_zero.S7,[12,13])&&ledger.delta_zero.S_low7===1,ledger.delta_zero);
 check("ledger-delta-one",same(ledger.delta_one.Q6_7_8,[4,0,0])&&same(ledger.delta_one.S6_7_8,[10,4,0])&&ledger.delta_one.T6===1&&ledger.delta_one.T8_upper===1,ledger.delta_one);
 check("no-native-or-actual-occurrence",meta.native_stages===0&&meta.scope.native_stages===0&&meta.scope.no_older_join_search===true,meta.scope);
 const findings=[
  "The earlier full5 source is preserved byte-for-byte before the final namespace end, including its public proof and all private helpers.",
  "The complete original imported audit is the literal prefix of the new full2 audit; each full5 statement is repeated exactly.",
  "The new domain has the same five arguments: admissibility, width at least9, and the exact first8 ending13. No guard or tail premise is added.",
  "The first actual guard remains conclusion-side and supplies U7=U8=9 together with the same reflected U carries7,8,9.",
  "Actual nongrowing equations derive the SAME R first9 [5,11,3,8,8,17,11,9,9].",
  "The two reflected R nines preserve a single actual binary bit; both values are retained in the proof and DATA.",
  "The zero bit yields S7=12 or13 and low carry at7 equal1, so its exact guard fails for every remaining binary inlet combination.",
  "The one bit yields S6,S7,S8=10,4,0 and reflected S carry8=0.",
  "Only T6=1 and T8<=1 are needed to force actual T low7=0 and reflected8=0; no T5 or T7 value is assumed.",
  "The one-bit terminal guard is exactly DoubleLowGuard4 1 0 and is false.",
  "The reflected inlet at guard index7 is backCarry8; the natural-number mirror normalization is explicit.",
  "The exact seventh iterPair and its width, admissibility and three later nongrowth clocks are inherited unchanged and used on the same row.",
  "The original two F8 wraps remain available from the unchanged first endpoint; the new guard obstruction supersedes, rather than reclassifies, the preliminary older join.",
  "The checks use only bounded binary carry completions for the new proof. No old graph, census, numeric orbit or predecessor search was executed.",
  "The parent author481/16 and the source-reviewed Q-five/helper authorities are reused without promoting their native status.",
  "This is an author source/API/arithmetic check, not Lean elaboration, official replay, independent peer review or actual196 realization."
 ];
 return{schema:"p196-seven-thirteen-two-guards-author-v1",verdict:"PASS_SOURCE_ONLY",checks:checks.length,findings_count:findings.length,
 source:input.files.source.pin,audit:input.files.audit.pin,full_arguments:[5,5],checks_detail:checks,findings,
 complete_types:meta.endpoints.map(x=>x.complete_type),R_states:rStates,Q_states:qStates,zero_guard_states:zeroGuardStates,one_guard_states:oneGuardStates,
 actual_U_bridge:u,reused_authorities:B.provenance,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}
