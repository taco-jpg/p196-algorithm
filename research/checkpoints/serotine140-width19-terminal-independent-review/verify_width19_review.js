function verifyWidth19Review(I) {
  const checks=[];
  const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  const s=I.source,a=I.audit,f=I.foundation,c=I.calculation;
  const module="P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion";
  const short=["sixteen_tail_width_nineteen_terminal_high","sixteen_tail_terminal_low_width_ne_nineteen"];
  const endpoints=short.map(n=>module+"."+n);
  const imports=t=>Array.from(t.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
  const prints=t=>Array.from(t.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm),m=>m[1]);
  ck("one accepted Foundation import",JSON.stringify(imports(s))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  ck("audit imports only selected module",JSON.stringify(imports(a))===JSON.stringify([module]));
  ck("exact source namespace",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"));
  ck("exact two source axiom commands",JSON.stringify(prints(s))===JSON.stringify(endpoints));
  ck("exact two audit axiom commands",JSON.stringify(prints(a))===JSON.stringify(endpoints));
  ck("source autoImplicit disabled",s.includes("set_option autoImplicit false\n"));
  ck("source async disabled",s.includes("set_option Elab.async false\n"));
  ck("source unchanged 100000 recursion option",s.includes("set_option maxRecDepth 100000\n"));
  ck("source unchanged 4000000 heartbeat option",s.includes("set_option maxHeartbeats 4000000\n"));
  ck("audit autoImplicit and async disabled",a.includes("set_option autoImplicit false\n")&&a.includes("set_option Elab.async false\n"));
  ck("both namespace opens explicit",s.includes("open DecimalDigits FoldedDecimal\nopen OverflowCarryNormalization CarryHistory\n")&&a.includes("open DecimalDigits FoldedDecimal\nopen OverflowCarryNormalization CarryHistory\n"));
  ck("no proof escape or native decision command",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
  ck("no added executable IO",!/#eval|\bIO\.|\bSystem\.|run_tac/.test(s));
  const decls=Array.from(s.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?) := by\n/gm));
  const examples=Array.from(a.matchAll(/^example([\s\S]*?) := by\n([\s\S]*?)(?=\n#print axioms)/gm));
  ck("exact public theorem inventory",JSON.stringify(decls.map(m=>m[1]))===JSON.stringify(short));
  ck("exact imported example inventory",examples.length===2);
  const rawTypes={},types={};
  for(let i=0;i<2;i++){
    ck("public and imported full type "+i,decls[i][2]===examples[i][1]);
    rawTypes[endpoints[i]]=decls[i][2];types[endpoints[i]]=decls[i][2].trim();
    const args=i===0?"s ha hprefix":"s L ha hprefix hterminal";
    ck("exact imported argument order "+i,examples[i][2].trim().replace(/\s+/g," ")==="exact "+endpoints[i]+" "+args);
  }
  ck("first endpoint has only three original callers",decls[0][2].includes("(s : Nat → Nat) (ha : Admissible 19 s)")&&!decls[0][2].includes("hclock")&&!decls[0][2].includes("Canonical"));
  ck("second endpoint has only five original callers",decls[1][2].includes("(s : Nat → Nat) (L : Nat) (ha : Admissible L s)")&&decls[1][2].includes("(hterminal : ∀ i, i < (iterPairs s L 9).1")&&!decls[1][2].includes("hclock"));
  ck("exact public terminal width and coefficient",decls[0][2].endsWith("(iterPairs s 19 9).1 = 22 ∧ (iterPairs s 19 9).2 10 = 11"));
  ck("exact public width exclusion",decls[1][2].endsWith("L ≠ 19"));
  const rows=[];
  for(const m of s.matchAll(/^private def row(\d+) : List Nat := (\[[^\n]+\])$/gm))rows[Number(m[1])]=JSON.parse(m[2]);
  ck("ten closed row literals",rows.length===10&&rows.every(Array.isArray));
  ck("finite getD representation has fixed zero default",s.includes("private def asColumns (xs : List Nat) : Nat → Nat :=\n  fun i => xs.getD i 0"));
  ck("actual Admissible symmetry projection used",s.includes("have hp := ha.2.2.2.1 i hi"));
  ck("initial transfer asks only equality below19",s.includes("∀ i, i < 19 → s i = asColumns row0 i"));
  ck("no unrestricted initial function equality introduced",!s.includes("s = asColumns row0")&&!s.includes("funext"));
  ck("carry API has exact bounded equality premise",f.includes("theorem carry_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, i ≤ L → carry q i = carry r i"));
  ck("output API has exact fitted equality premise",f.includes("theorem output_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, i < L → output q i = output r i"));
  ck("extended API covers all queried indices",f.includes("theorem extended_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, extended q L i = extended r L i"));
  ck("actual Foundation iterPairs recurrence used",f.includes("def iterPairs (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat)\n  | 0 => (L,q)\n  | k+1 =>\n    let prev := iterPairs q L k\n    (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)"));
  ck("exact three existing congruence APIs called",s.includes("carry_congr_upto q r L h L (Nat.le_refl L)")&&s.includes("output_congr_upto q r L h (L - 1 - i) hjL")&&s.includes("extended_congr_upto q r L h (L + 1 - 1 - i)"));
  ck("advance uses finite state agreement",s.includes("next_state_congr (iterPairs s L k).2\n    (asColumns xs) xs.length hstate.2"));
  ck("advance transports fitted output only",s.includes("exact (hc.2 i hfit).trans (hstep.2 ⟨i, hi⟩)"));
  const steps=Array.from(s.matchAll(/^private theorem step(\d+) :([\s\S]*?) := by\n  decide/gm));
  ck("exact nine kernel decide certificate sites",steps.length===9);
  for(let k=0;k<9;k++){
    ck("step"+k+" consumes adjacent row declarations",Number(steps[k][1])===k&&steps[k][2]===`\n    nextWidth (asColumns row${k}) row${k}.length = row${k+1}.length ∧\n      (∀ i : Fin row${k+1}.length,\n        nextColumns (asColumns row${k}) row${k}.length i.val =\n          asColumns row${k+1} i.val)`);
    ck("advance chain index "+k,s.includes(`have h${k+1} := advance s 19 ${k} row${k} row${k+1} h${k} step${k}`));
  }
  ck("only nine advance calls",Array.from(s.matchAll(/:= advance s 19 /g)).length===9);
  ck("terminal high extracted from same ninth state",s.includes("exact ⟨h9.1, h9.2 10 (by decide)⟩"));
  ck("terminal low proof specializes exact high endpoint",s.includes("obtain ⟨hw, hv⟩ := sixteen_tail_width_nineteen_terminal_high s ha hprefix"));
  ck("terminal low contradiction uses fitted index10",s.includes("have hi : 10 < (iterPairs s 19 9).1 := by rw [hw]; decide\n  have h := hterminal 10 hi\n  rw [hv] at h\n  omega"));
  ck("no trailing redundant rfl after rw",!/\brw[^\n]*;\s*rfl/.test(s));
  const calculationChecks=[],rc=(name,pass,detail=null)=>{calculationChecks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);},computed=[];
  for(let k=0;k<10;k++){
    const q=rows[k],L=q.length,carry=[0],digits=[];
    for(let i=0;i<L;i++){digits.push((q[i]+carry[i])%10);carry.push(Math.floor((q[i]+carry[i])/10));}
    rc("row"+k+"_literal_equals_calculation",JSON.stringify(q)===JSON.stringify(c.rows[k].coefficients));
    rc("row"+k+"_width_equals_calculation",L===c.rows[k].width);
    rc("row"+k+"_all_carries_equal_calculation",JSON.stringify(carry)===JSON.stringify(c.rows[k].carries));
    rc("row"+k+"_final_carry",carry[L]===c.rows[k].total_carry);
    rc("row"+k+"_finite_admissibility",L>0&&q[0]>0&&q.every((n,i)=>n<=18&&n===q[L-1-i])&&(L%2===0||q[(L-1)/2]%2===0));
    const digitsNext=carry[L]===0?digits:digits.concat([carry[L]]),next=digitsNext.map((n,i)=>n+digitsNext[digitsNext.length-1-i]);
    if(k<9){rc("step"+k+"_width",next.length===rows[k+1].length);for(let i=0;i<next.length;i++)rc("step"+k+"_coefficient_"+i,next[i]===rows[k+1][i],{computed:next[i],expected:rows[k+1][i]});}
    computed.push({row:k,width:L,carry,output_digits:digits,total_carry:carry[L],next_width:digitsNext.length,next_columns:k<9?next:null});
  }
  rc("selected_prefix_matches_row0",JSON.stringify(rows[0].slice(0,10))===JSON.stringify([7,4,9,9,9,1,9,9,9,16]));
  rc("row0_reflection_fixes_all_19_positions",rows[0].every((n,i)=>n===rows[0][18-i]));
  rc("terminal_width22_coefficient10_is11",rows[9].length===22&&rows[9][10]===11);
  rc("terminal_index10_fits",10<rows[9].length);
  rc("terminal_low_contradiction",rows[9][10]>9);
  return {checks,checks_passed:checks.length,checks_failed:0,calculation_checks:calculationChecks,calculation_checks_passed:calculationChecks.length,raw_full_public_types:rawTypes,full_public_types:types,full_expanded_types:types,endpoints,computed_rows:computed,native_acceptance:false,native_calls:0};
}
