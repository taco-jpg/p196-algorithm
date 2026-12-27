"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function balanced(s){const st=[],m={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))st.push(c);if(")]}".includes(c)&&st.pop()!==m[c])return false;}return st.length===0;}
 const S=input.files.source.raw,A=input.files.audit.raw,M=JSON.parse(input.files.endpoints.raw),L=JSON.parse(input.files.ledger.raw);
 for(const[k,x]of Object.entries(input.files))check("file-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.parent))check("parent-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.dependencies))check("dependency-"+k,same(pin(x.raw),x.pin),x.pin);
 check("diagnostic-summary-pin",same(pin(B.diagnostic_data.summary.raw),B.diagnostic_data.summary.pin),B.diagnostic_data.summary.pin);
 check("two-whole-builds",input.custody.two_builds_exact===true,input.custody);
 check("code-input-saved-first",input.custody.builder.whole_readback&&input.custody.input.whole_readback&&input.custody.builder.saved_before_execution&&input.custody.input.saved_before_execution,input.custody);
 const end="\nend "+B.module+"\n",start=S.indexOf("\n/-! The earlier full3 source remains literal.");
 check("whole-parent-source-inverse",start>0&&S.slice(0,start)+end===B.parent.source.raw,B.parent.source.pin);
 check("whole-parent-audit-prefix",A.startsWith(B.parent.audit.raw),B.parent.audit.pin);
 const ns=["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction","seven_ten_eleven_three_guard_restriction","eleven_q_fourteen_eighth_guard_restriction"],ds=ns.map(n=>P.decl(S,"theorem "+n));
 check("full4-arities",same(ds.map(x=>x.names.length),[6,5,5,5]),ds.map(x=>x.names));
 check("metadata",M.full_endpoints===4&&same(M.arguments,[6,5,5,5])&&same(M.source,pin(S))&&same(M.audit,pin(A)),M);
 for(let i=0;i<ns.length;i++){
  const d=ds[i],fq=B.module+"."+ns[i],t="∀ "+d.domain+", "+d.result;
  check("full-literal-audit-"+i,A.includes("example : "+t+" := @"+fq+"\n\n#print axioms "+fq),t);
  check("header-balanced-"+i,balanced(d.header),pin(d.header));
  if(i<3)check("old-public-exact-"+i,block(S,"theorem "+ns[i])===block(B.parent.source.raw,"theorem "+ns[i]),pin(block(S,"theorem "+ns[i])));
 }
 const d=ds[3],p=C(d.body),dom=C(d.domain),res=C(d.result);
 check("new-header-exact",d.header===B.header,pin(d.header));
 check("new-proof-exact",d.body.trim()===B.proof.trim(),pin(d.body.trim()));
 check("same-five-domain",same(d.names,["f","L","hf","hRoom","hPrefix"]),d.names);
 check("room-nine-only",dom.includes(C("(hRoom : 9≤L)"))&&!/(DoubleLowGuard|q 7|10≤L|Palindrome|Canonical|backCarry|selected)/.test(d.domain),d.domain);
 check("exact-fixed-prefix8",dom.includes(C("[f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]=[18,16,13,5,17,6,9,11]")),d.domain);
 check("Q14-conclusion-only",res.includes(C("q 7=14 →")),d.result);
 check("only-eighth-guard",same(Array.from(d.result.matchAll(/DoubleLowGuard \(s (\d+)\)/g),x=>+x[1]),[8]),d.result);
 check("all-options-and-imports-unchanged",S.slice(0,S.indexOf("namespace "))===B.parent.source.raw.slice(0,B.parent.source.raw.indexOf("namespace ")),"Original imports/resource/options unchanged.");
 check("ordinary-source-only",!/(\bsorry\b|\badmit\b|native_decide|by_contra|^axiom |\bunsafe\b|set_option\s+linter)/m.test(S),"No native or new axiom features.");
 const old=JSON.parse(B.parent.author_report.raw);
 check("prior231-reused",old.checks===231&&old.findings_count===18&&old.native_stages===0,{pin:B.parent.author_report.pin,rerun:false});
 check("peer1332-bound",B.inherited_peer.checks===1332&&B.inherited_peer.findings===23&&B.inherited_peer.source_unchanged===B.parent.source.pin.git_blob,B.inherited_peer);
 const facts=[
 ["prefix-seven","congrArg (fun xs : List Nat => xs.take 7) hPrefix"],
 ["prefix-eleven","congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix"],
 ["same-F-frame","frame_F_ten_eleven f L hf hRoom hPrefix7 ⟨by omega,by omega⟩"],
 ["same-A-frame","frame_A_zero_one a (L+1) hA (by omega) hAPrefix (by omega)"],
 ["same-E-frame","frame_E_seven_eight e (L+2) hE (by omega) hEPrefix ⟨by omega,by omega⟩"],
 ["same-D-frame","frame_D_ten_eleven d (L+3) hD (by omega) hDPrefix ⟨by omega,by omega⟩"],
 ["same-U-frame","frame_U_six_small u (L+3) hU (by omega) hUPrefix hU7"],
 ["same-R-frame","frame_R_twelve_small r (L+3) hR (by omega) hRPrefix hR7"],
 ["same-Q-frame","frame_Q_five q (L+3) hQ (by omega) hQPrefix ⟨hQ7Lower,hQ7Upper⟩"],
 ["same-iterates","rw [hSix,hSeven]"],
 ["same-Q14","change q 7=14 at hQ14"],
 ["D-back8","have hDBack8 : backCarry d (L+3) 8=1"],
 ["U-back8","have hUBack8 : backCarry u (L+3) 8=0"],
 ["R-back8","have hRBack8 : backCarry r (L+3) 8=1"],
 ["S7","have hS7 : s 7=10"],
 ["S-low8","have hSLow8 : carry s 8=1"],
 ["U-upper","have hU8Upper : u 8≤9"],
 ["R-lower","have hR8Lower : 9≤r 8"],
 ["U-lower","have hU8Lower : 4≤u 8"],
 ["D-range","have hD8Range : 11≤d 8 ∧ d 8≤14"],
 ["E-range","have hE8Range : 3≤e 8 ∧ e 8≤6"],
 ["D-E-correlation","have hD8eq : d 8=e 8+8"],
 ["actual-U-equation","have hUEq : u 8+19=2*d 8+backCarry d (L+3) 9"],
 ["actual-R-equation","have hREq : r 8=2*u 8+backCarry u (L+3) 9"],
 ["all-frame-fields","refine ⟨rfl,hS,hS7,hSLow8,hDBack8,hUBack8,hRBack8,hUEq,hREq,?_⟩"],
 ["E3-exclusion","have hNotThree : e 8≠3"],
 ["E3-D-back9","have hDBack9 : backCarry d (L+3) 9=1"],
 ["E3-U-back9","have hUBack9 : backCarry u (L+3) 9=1"],
 ["E3-D9-bound","have hD9Upper : d 9≤13"],
 ["E3-growth-nine","growing_balance e (L+2) 9 hE (by omega) (by omega) hEGrow"],
 ["E3-output-bound","have ho : output e 9<10 := Nat.mod_lt _ (by decide)"],
 ["E3-U9-bound","have hU9Upper : u 9≤8"],
 ["E3-actual-back-recurrence","backCarry u (L+3) 9=(u 9+backCarry u (L+3) 10)/10"],
 ["E6-exclusion","have hNotSix : e 8≠6"],
 ["E6-U-nine","have hU8 : u 8=9"],
 ["E6-U-next-back","back_nine_step u (L+3) 8 hU (by omega) hU8"],
 ["E6-R-eighteen","have hR8 : r 8=18"],
 ["E6-Q-eight","have hQ8eq : q 8=16+backCarry r (L+3) 9"],
 ["E6-S-eight","have hS8eq : s 8+4=q 8"],
 ["E6-guard-cases","have hS8Cases : s 8=12 ∨ s 8=13"],
 ["remaining-E","have hE8Cases : e 8=4 ∨ e 8=5"],
 ["F-wrap-first","have hF8 : f 8=1 ∨ f 8=10"],
 ["F-wrap-second","have hF8 : f 8=2 ∨ f 8=11"],
 ["first-result","exact Or.inl ⟨hF8,hA8,hFour,by omega⟩"],
 ["second-result","exact Or.inr ⟨hF8,hA8,hFive,by omega⟩"]
 ];
 for(const[id,frag]of facts)check("proof-"+id,p.includes(C(frag)),frag);
 const three=d.body.slice(d.body.indexOf("have hNotThree"),d.body.indexOf("have hNotSix"));
 check("E3-no-guard-needed",!three.includes("hGuard8")&&!three.includes("DoubleLowGuard"),"The E8=3 contradiction is actual column arithmetic alone.");
 check("no-older-context",!/(backCarry [kjcb] |Canonical|Palindrome|FirstHit|FullProfiledRun)/.test(d.header),"No older-row or actual caller strengthened.");
 check("no-F9-assumption",!d.domain.includes("f 9")&&!d.body.includes("growing_balance f L 9"),"All ninth-column reasoning starts at the already-longer E/D/U rows.");
 const div=x=>Math.floor(x/10),ng=(q,l,b,bn)=>2*q+l+bn-10*(div(q+l)+b),grow=(q,prev,l,b,bprev)=>q+prev+l+b-10*(div(q+l)+bprev);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const seven=[];
 for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++){
  const u=2+db,r=2*u+ub,q=2*r+1+rb;if(q===14)seven.push({db,ub,rb,u,r,q});
 }
 check("seventh-unique-bits",same(seven,[{db:1,ub:0,rb:1,u:3,r:6,q:14}]),seven);
 const dut=[];
 for(let d8=0;d8<=18;d8++)for(let db9=0;db9<=1;db9++){
  if(div(d8+db9)!==1)continue;const u8=ng(d8,1,1,db9);if(u8<0||u8>18)continue;
  for(let ub9=0;ub9<=1;ub9++){
   if(div(u8+ub9)!==0)continue;const r8=ng(u8,0,0,ub9);if(r8<0||r8>18)continue;
   for(let rb9=0;rb9<=1;rb9++){
    if(div(r8+rb9)!==1)continue;const x={d8,db9,u8,ub9,r8,rb9};dut.push(x);
    check("actual-DUR-eight-"+dut.length,d8>=11&&d8<=14&&u8>=4&&u8<=9&&r8>=9&&u8+19===2*d8+db9&&r8===2*u8+ub9,x);
   }
  }
 }
 check("DUR-point-nonempty",dut.length>0,{states:dut.length});
 const e8rows=[];
 for(let e8=0;e8<=11;e8++)for(let eb9=0;eb9<=1;eb9++){
  const eb8=div(e8+eb9),d8=grow(e8,8,0,eb8,0);
  if(d8<11||d8>14)continue;const x={e8,eb9,eb8,d8};e8rows.push(x);
  check("E8-to-D8-"+e8rows.length,e8>=3&&e8<=6&&eb8===0&&d8===e8+8,x);
 }
 check("E8-range-complete",same([...new Set(e8rows.map(x=>x.e8))],[3,4,5,6]),e8rows);
 const e3=dut.filter(x=>x.d8===11);
 check("E3-forced-backs",e3.length>0&&e3.every(x=>x.u8===4&&x.db9===1&&x.ub9===1&&x.r8===9),e3);
 const e9bounds=[];
 for(let e9=0;e9<=18;e9++)for(let eb10=0;eb10<=1;eb10++){
  const eb9=div(e9+eb10),d9=grow(e9,3,0,eb9,0);e9bounds.push({e9,eb10,eb9,d9});
  check("E3-growth-D9-upper-"+e9bounds.length,d9>=0&&d9<=13,{e9,eb10,eb9,d9});
 }
 const e3Impossible=[];
 for(let d9=9;d9<=13;d9++)for(let db10=0;db10<=1;db10++)for(let ub10=0;ub10<=1;ub10++){
  if(div(d9+db10)!==1)continue;const u9=ng(d9,1,1,db10);
  check("E3-U9-small-"+d9+"-"+db10+"-"+ub10,u9<=8,{d9,db10,u9,ub10});
  if(div(u9+ub10)===1)e3Impossible.push({d9,db10,u9,ub10});
 }
 check("E3-no-actual-back1",e3Impossible.length===0,e3Impossible);
 const e6=dut.filter(x=>x.d8===14);
 check("E6-forced-R18",e6.length>0&&e6.every(x=>x.u8===9&&x.db9===0&&x.ub9===0&&x.r8===18),e6);
 const e6final=[];
 for(let rb9=0;rb9<=1;rb9++){
  const q8=ng(18,0,1,rb9),s8=grow(q8,14,1,1,1);e6final.push({rb9,q8,s8});
  check("E6-Q-S-"+rb9,q8===16+rb9&&s8===12+rb9,{rb9,q8,s8});
  for(let sb9=0;sb9<=1;sb9++)for(let tl8=0;tl8<=1;tl8++)for(let tb9=0;tb9<=1;tb9++)
   check("E6-eighth-guard-false-"+[rb9,sb9,tl8,tb9].join("-"),!guard(s8,1+sb9,tl8+tb9),{s8,lowS8:1,sb9,tl8,tb9});
 }
 const arows=[],frows=[];
 for(let a8=0;a8<=11;a8++)for(let ab9=0;ab9<=1;ab9++){
  const ab8=div(a8+ab9),e8=grow(a8,1,0,ab8,0);
  if(e8!==4&&e8!==5)continue;const x={a8,ab9,ab8,e8};arows.push(x);
  check("final-A8-"+arows.length,a8===e8-1,x);
 }
 for(let f8=0;f8<=18;f8++)for(let fb9=0;fb9<=1;fb9++){
  const fb8=div(f8+fb9),a8=grow(f8,11,1,fb8,1);
  if(a8!==3&&a8!==4)continue;const x={f8,fb9,fb8,a8};frows.push(x);
  check("final-F8-"+frows.length,a8===3?[1,10].includes(f8):[2,11].includes(f8),x);
 }
 check("both-wraps-kept",same([...new Set(frows.map(x=>x.f8))],[1,2,10,11]),frows);
 check("ledger-complete",same(L.remaining,[{F8:[1,10],A8:3,E8:4,D8:12},{F8:[2,11],A8:4,E8:5,D8:13}])&&L.no_guard9_needed&&L.no_older_context_added,L);
 const findings=[
  "Author source/API/DATA review only; all new Lean source remains uncompiled.",
  "The whole inherited full3 source and audit remain literal. The successor adds exactly one full5 endpoint, yielding full4 arities6/5/5/5.",
  "The five caller inputs are admissible F,room9 and its fixed first8 ending11; Q7=14 and the SAME eighth guard remain conclusion-side.",
  "The existing exact frame helpers supply all actual row relations and widths. No previous scalar table or graph was reexecuted.",
  "Q7=14 forces D/U/R reflected8 bits1/0/1 and the correlated seventh values U7=3,R7=6,S7=10.",
  "Actual quotient and nongrowth equations give4<=U8<=9,11<=D8<=14,and3<=E8<=6.",
  "The E8=3 arm is impossible without any guard: it forces D/U-back9=1 but the growing E equation gives D9<=13 and then U9<=8.",
  "That arm's contradiction uses the actual reflected U recurrence, which requires U9>=9. No arbitrary tail or strengthened F-width premise is supplied.",
  "The E8=6 arm forces U8=9,R8=18,Q8=16or17,S8=12or13 and lowS8=1; both exact eighth guards fail.",
  "The remaining E8=4/5 branches fix A8=3/4 and D8=12/13, correlated with F8 wraps1/10 or2/11.",
  "Both actual next reflected bits remain in the returned U/R equations. No unproved carry equality or selected-Q certificate is added.",
  "The older K/J/C/B exit-family context is not required by this refinement and is not silently promoted into the caller.",
  "The already-reviewed actual8 adapter8936 retains every guard of the SAME S under Pal(t+7), so Root can compose this new point in its Q7=14 branch.",
  "Other ten/eleven pairs and all earlier endpoints remain available unchanged. No whole pair exclusion or actual occurrence is claimed.",
  "The separate saved column9 extension is diagnostic only. Its old column8 producer was not rerun, and its complete output is preserved through three genuine parts.",
  "The focused arithmetic checks independently evaluate only the new quotient/balance implications and both correlated wraps.",
  "Code and complete inputs were saved and whole-read before execution; two source builds and two author reports must agree exactly."
 ];
 return{schema:"p196-eleven-fourteen-eighth-author-v1",verdict:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings_count:findings.length,checks_detail:checks,findings,
  source:pin(S),audit:pin(A),full_arguments:[6,5,5,5],complete_types:ds.map(x=>"∀ "+x.domain+", "+x.result),
  seventh_bits:seven,DUR_eight:dut,E8_rows:e8rows,E3_rows:e3,E3_growth_bounds:e9bounds,E3_contradictory_rows:e3Impossible,E6_rows:e6,E6_guard_rows:e6final,A8_rows:arows,F8_rows:frows,
  inherited_peer:B.inherited_peer,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}