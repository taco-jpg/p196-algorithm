function check(I){
  const {U,H,X}=new Function(I.support_code+"return {U,H,X};")();
  const checks=[],mathChecks=[],projections=[],applications=[];
  const norm=s=>s.replace(/\s+/g,"");
  function ck(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
  for(const[k,v]of Object.entries(I.files))ck("pin."+k,JSON.stringify(U.pin(v.raw))===JSON.stringify(v.pin),v.pin);
  const s=I.files.source.raw,a=I.files.audit.raw,m=JSON.parse(I.files.metadata.raw);
  const ps=s.replace(/^private theorem /gm,"theorem ");
  const sig=n=>H.signature(ps,n),bs=n=>H.binders(sig(n).header,n);
  const publics=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
  ck("public.exact_names",JSON.stringify(publics)===JSON.stringify(I.public_names),publics);
  ck("public.exact_arities",JSON.stringify(publics.map(n=>bs(n).length))===JSON.stringify(I.arities),publics.map(n=>({name:n,arity:bs(n).length})));
  ck("source.no_holes_or_unsafe",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")),null);
  ck("source.exact_imports",JSON.stringify(s.split("\n").filter(l=>/^import /.test(l)))===JSON.stringify(["import P196.Direct196Nongrowth.SevenFourFollowingCorridor","import P196.Direct196Nongrowth.Double"]),null);
  for(const n of I.copy_names)ck("copy."+n,H.block(s,n)===H.block(I.files.root36Source.raw,n),U.pin(H.block(s,n)));
  const auditParts=a.split(/\n(?=example\b)/).slice(1);
  ck("audit.example_count",auditParts.length===publics.length,auditParts.length);
  for(let i=0;i<publics.length;i++){
    const n=publics[i],d=sig(n),e=H.signature(auditParts[i],"",true);
    ck("audit.domain."+n,d.binders===e.binders,{source:d.binders,audit:e.binders});
    ck("audit.result."+n,d.result===e.result,{source:d.result,audit:e.result});
    const full="exact "+m.module+"."+n+" "+bs(n).map(x=>x.name).join(" ");
    ck("audit.complete_application."+n,norm(auditParts[i].slice(auditParts[i].indexOf(":= by")+5))===norm(full),{arity:bs(n).length,application:full});
    ck("metadata.contract."+n,m.endpoints[i].header===d.header&&m.endpoints[i].result===d.result&&JSON.stringify(m.endpoints[i].arguments)===JSON.stringify(bs(n)),m.endpoints[i].arity);
    ck("axioms.print."+n,s.includes("#print axioms "+n),null);
  }
  ck("guard.definition_exact",norm(H.block(I.files.guardSource.raw.replace(/\/-[\s\S]*?-\//g,""),"DoubleLowGuard"))===norm("def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))"),null);
  const engine=new Function("X","norm","ck","mathChecks",I.math_engine+"return {prove};")(X,norm,ck,mathChecks);
  for(const n of I.new_scalar_names){
    const d=sig(n),b=bs(n),variables=b.filter(x=>x.type==="Nat").map(x=>x.name),props=b.filter(x=>x.type!=="Nat");
    ck("scalar.no_function_variables."+n,b.every(x=>x.type==="Nat"||/^_h/.test(x.name)),b);
    const target=d.result==="False"?"0=1":d.result;
    const bits=n==="narrow_low_one_to_four"?["dn"]:n==="narrow_fourteen_growing"?["en"]:[];
    engine.prove(n,props.map(x=>x.type),target,bits);
    if(bits.length)engine.prove(n+".binary_cut",[bits[0]+"≤1"],bits[0]+"=0 ∨ "+bits[0]+"=1");
  }
  for(const v of[7,8,17]){
    const r=v%5;
    ck("guard.closed_residue."+v,r===(v===8?3:2),{value:v,modulus:5,residue:r});
    const guard=r+"=0 ∨ ("+r+"=1 ∧ 2*(1+h)+t≤5) ∨ ("+r+"=2 ∧ 1+h=0 ∧ t≤1) ∨ ("+r+"=4 ∧ (1+h=2 ∨ (1+h=1 ∧ 1≤t)))";
    engine.prove("guard_lower_one_"+v,[guard],"0=1");
  }
  function project(id,type,path,want){
    const got=X.project(type,path.split(".").filter(Boolean).map(Number));
    ck("projection."+id,norm(got)===norm(want),{path,got,want});projections.push({id,path,type,result:got});
  }
  const col=sig("column_constraints").result;
  const fields={"1":"q i≤18","2.2.1":"carry q (i+1)≤1","2.2.2.2.1":"backCarry q L (i+1)≤1",
    "2.2.2.2.2.1":"10*carry q (i+1)≤q i+carry q i",
    "2.2.2.2.2.2.1":"q i+carry q i≤10*carry q (i+1)+9",
    "2.2.2.2.2.2.2.2":"q i+backCarry q L (i+1)≤10*backCarry q L i+9"};
  for(const[p,t]of Object.entries(fields))project("column."+p,col,p,t);
  const corr=H.signature(I.files.root36Source.raw,"two_nongrowing_one_zero_zero_bounds").result;
  const corrFields={"1":"10≤d i","2.1":"d i≤12","2.2.1":"carry d (i+1)=1","2.2.2.1":"u i≤4","2.2.2.2.1":"carry u (i+1)=0","2.2.2.2.2.2.1":"u i+20=2*d i+backCarry d N (i+1)","2.2.2.2.2.2.2":"r i=2*u i+backCarry u N (i+1)"};
  for(const[p,t]of Object.entries(corrFields))project("root36."+p,corr,p,t);
  const grow=H.signature(I.files.root36Source.raw,"three_growing_one_eight_sixteen_corridor").result;
  const growFields=["4≤a i","a i≤6","a i+6=d i","e i=d i+2","backCarry a (N+1) i=0","carry a (i+1)=0","backCarry e (N+2) i=1","carry e (i+1)=1","carry f (i+1)=backCarry f N i","f i+1=a i+9*backCarry f N i"];
  for(let k=0;k<growFields.length;k++)project("growing.unpack."+k,grow,"2.".repeat(k)+"1",growFields[k]);
  const rootArity=[["two_nongrowing_one_zero_zero_bounds",15],["three_growing_one_eight_sixteen_corridor",21]];
  for(const[n,k]of rootArity)ck("root36.public_arity."+n,H.binders(H.signature(I.files.root36Source.raw,n).header,n).length===k,k);
  function has(id,n,part){ck("body."+id,H.block(s,n).includes(part),part);}
  has("guard.actual_double","guard_one_excludes_seven_eight_seventeen","unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard");
  for(const v of[7,8,17])has("guard.kernel_constant_"+v,"guard_one_excludes_seven_eight_seventeen","have hMod : "+v+"%5="+(v===8?3:2)+" := by decide");
  const pn="guarded_twelve_current_ports",main="seven_four_twelve_and_five_fourteen_impossible";
  const pd=bs(pn),md=bs(main),pget=n=>pd.find(x=>x.name===n)?.type,mget=n=>md.find(x=>x.name===n)?.type;
  ck("ports.guard_same_after_index",norm(pget("hGuard"))===norm("_root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+backCarry s (N+1) (i+1)) z"),pget("hGuard"));
  ck("main.guard_same_after_index",norm(mget("hGuard"))===norm("_root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+backCarry s (N+4) (i+1)) z"),mget("hGuard"));
  ck("guard.second_inlet_unrestricted",pd.some(x=>x.name==="z"&&x.type==="Nat")&&md.some(x=>x.name==="z"&&x.type==="Nat")&&pd.filter(x=>/z/.test(x.type)).every(x=>x.name==="hGuard")&&md.filter(x=>/z/.test(x.type)).every(x=>x.name==="hGuard"),null);
  ck("main.original_room_only",mget("hi")==="i<N"&&!md.some(x=>x.name==="hRoom"),null);
  ck("main.no_next_guard",md.filter(x=>/DoubleLowGuard/.test(x.type)).length===1&&!md.some(x=>/^hGuardNext/.test(x.name)),null);
  ck("ports.no_after_q_s_premise",!pd.some(x=>x.name!=="hGuard"&&/backCarry\s+(?:q|s)\s+\(?N/.test(x.type)&&/\(i\+1\)/.test(x.type)),null);
  ck("main.no_m_phase_premise",!md.some(x=>x.name==="m"||/\bbackCarry m\b/.test(x.type)),null);
  ck("ports.result_exact_twelve_fields",H.chain(sig(pn).result).length===12,H.chain(sig(pn).result));
  has("r9_to_q9",pn,"have hQNine := narrow_nine_image (q i)");
  has("r9_to_guard_contradiction",pn,"rcases hSBad with hSeven | hEight\n    · exact hExcluded.1 hSeven\n    · exact hExcluded.2.1 hEight");
  has("q18_to_guard_contradiction",pn,"exact False.elim (hExcluded.2.2 hSSeventeen)");
  has("full_current_ports",pn,"exact ⟨hFour.1,hREight,hQSeventeen,hFinish.2,\n    hCorr.2.2.1,hCorr.2.2.2.2.1,hRN,hQN,\n    hFour.2,hUBNext,hFinish.1,hQB⟩");
  has("nongrowth_next","two_nongrowing_zero_zero_zero_small","exact narrow_low_one_to_four\n    (d i) (u i) (carry d (i+1)) (backCarry d N (i+1))\n    uRow.1 hDCol.2.2.1 dLo dBack eD'");
  has("grow_strict_room","growing_fourteen_next_lower","growing_balance e L (i+1) he (Nat.zero_lt_succ i) hRoom hEG");
  ck("grow_strict_room_type",bs("growing_fourteen_next_lower").find(x=>x.name==="hRoom").type==="i+1<L",null);
  has("grow_frame_normalization","growing_fourteen_next_lower","simpa only [Nat.add_sub_cancel,hED,hFrame.1,hFrame.2.1,hFrame.2.2] using hEq");
  has("grow_actual_next","growing_fourteen_next_lower","(e (i+1)) (d (i+1)) (carry e (i+2)) (backCarry e L (i+1))");
  has("same_next_d_comparison",main,"exact narrow_incompatible_next (d (i+1)) hSmall hLarge");
  has("e14_from_same_d12",main,"simpa only [hTwelve] using hEDValue");
  has("same_low_back_e",main,"⟨hEFourteen,hELowNext,hEBack⟩");
  const currentCall="d u r q s (N+3) i z hd hu hr hq hi0 hRoom.1\n      hDNG hUNG hRNG hQG hDU hUR hRQ hQS hLow hBack\n      hQPrevious hQBackPrevious hSLow hGuard hTwelve";
  has("ports_complete_call",main,currentCall);
  ck("ports_call_arity",H.words(currentCall).length===29,H.words(currentCall));
  applications.push({caller:main,callee:pn,arguments:H.words(currentCall)});
  const smallCall="d u r (N+3) (i+1) hd hu hr hRoom.2.2 hDNG hUNG hDUNext hURNext\n      ⟨hDLowNext,hULowNext⟩ ⟨hDBackNext,hUBackNext,hRBackNext⟩";
  has("small_complete_call",main,smallCall);
  ck("small_call_arity",H.words(smallCall).length===bs("two_nongrowing_zero_zero_zero_small").length,H.words(smallCall));
  applications.push({caller:main,callee:"two_nongrowing_zero_zero_zero_small",arguments:H.words(smallCall)});
  const largeCall="e d (N+2) i he hRoom.2.1 hEG hEDNext\n      ⟨hEFourteen,hELowNext,hEBack⟩";
  has("large_complete_call",main,largeCall);
  ck("large_call_arity",H.words(largeCall).length===bs("growing_fourteen_next_lower").length,H.words(largeCall));
  applications.push({caller:main,callee:"growing_fourteen_next_lower",arguments:H.words(largeCall)});
  for(const n of[pn,main,"two_nongrowing_zero_zero_zero_small","growing_fourteen_next_lower"])
    ck("source.no_broad_omega."+n,!/\bomega\b/.test(H.block(s,n)),null);
  ck("root36.no_replay",I.reuse.root36.rerun===false&&I.reuse.root36.native==="UNCOMPILED",I.reuse.root36);
  const findings=[
    "The public guard is the existing exact DoubleLowGuard with current lower-one S and its next reflected inlet.",
    "The second guard inlet z is arbitrary; no unlisted restriction is added.",
    "Current D12 yields U4 and outgoing reflectedD0 by Root36's exact balance.",
    "R9 yields Q9 and S7 or S8, contradicted by the actual lower-one guard.",
    "R8 yields Q17 or Q18; Q18 yields forbidden S17.",
    "The retained current row is U4/R8/Q17/S16 with outgoing reflected D/U/R000.",
    "The outgoing lower D/U10 frame and SAME next nongrowing maps force Dnext at most one.",
    "Current E14 and its actual outgoing lower/current reflected bits force SAME Dnext at least four.",
    "Strict room for the E next column is derived from the original current F room.",
    "No S-next guard is used.",
    "No reflected-after Q or S value is prescribed.",
    "Neither M phase is constrained by this local supplier.",
    "Both F5 and F14 imply D12 through the retained Root36 equations.",
    "All three imported audits supply every explicit argument.",
    "Root36 source/API is reused; its author152/linear517 is not rerun.",
    "This is source-only author verification, not Lean elaboration or an actual24 attachment."
  ];
  return JSON.stringify({schema:"p196-seven-four-twelve-author-report-v1",status:"AUTHOR_SOURCE_ONLY_PASS",
    source:I.files.source.pin,audit:I.files.audit.pin,checks,check_count:checks.length,
    new_implications:mathChecks.length,negated_clause_runs:mathChecks.reduce((n,x)=>n+x.runs.length,0),mathChecks,
    projections,applications,findings,public_arities:I.arities,reuse:I.reuse,
    native_calls:0,actual24_edits:0,parent_suite_replays:0},null,2)+"\n";
}
