function review(input){
 const H=new Function(input.hash_source)(),P=new Function(input.parser+";return {declaration,firstConj,compact};")(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),flat=P.compact;
 const ok=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);};
 for(const [body,pin]of[["parent_source","parent"],["parent_audit","parent_audit"],["first_source","first"],["first_audit","first_audit"],["third_source","third"],["third_audit","third_audit"]])
  ok("exact supplier "+body,eq(H.textPin(input[body]),input.source_pins[pin]));
 ok("exact Foundation source",eq(H.textPin(input.foundation),input.foundation_pin));
 const names=["actual196_current_six_width_and_older_split","actual196_current_six_older_split"];
 const s=names.map(n=>P.declaration(input.source,"theorem "+n));
 const examples=[...input.audit.matchAll(/\bexample\n/g)].map(m=>m.index);
 ok("exactly two audit examples",examples.length===2);
 const a=examples.map(i=>P.declaration(input.audit.slice(i),"example"));
 const ps=P.declaration(input.parent_source,"theorem actual196_older_middle_forces_eight");
 const pa=P.declaration(input.parent_audit,"example");
 const f=P.declaration(input.first_source,"theorem actual196_first_older_width_sixteen");
 const t=P.declaration(input.third_source,"theorem actual196_older_third_growing_sixth");
 for(const [name,d]of[["new24",s[0]],["audit24",a[0]],["first24",f],["third24",t]])
  ok("identical original24 domain "+name,d.args.length===24&&eq(d.args,ps.args)&&eq(d.groups,ps.groups));
 ok("literal parent audit domain retained",eq(a[0].groups,pa.groups));
 ok("direct actual orbit caller has only six arguments",eq(s[1].args,["t","d","L","hd","hL","hCurrent"])&&eq(s[1].groups,a[1].groups));
 const sc=P.firstConj(s[0].result),ac=P.firstConj(a[0].result);
 ok("entire middle source parent retained",sc.first===ps.result);
 ok("entire expanded middle audit retained",ac.first===pa.result);
 ok("exact new source consequence",flat(sc.tail)===flat("∧ "+input.new_conclusion));
 ok("exact new audit consequence",flat(ac.tail)===flat("∧ "+input.new_conclusion));
 ok("direct source and audit complete types agree",flat(s[1].result)===flat(a[1].result));
 function balanced(q){const st=[],p={")":"(","]":"[","}":"{"};for(const c of q){if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==p[c])return false;}return !st.length;}
 for(const [j,d]of [...s,...a].entries())ok("balanced complete result "+j,balanced(d.result));
 ok("only three direct project imports",eq(input.source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.ActualElevenOlderMiddleEight","import P196.Direct196Nongrowth.ActualElevenFirstMinimumWidth","import P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingSixth"]));
 ok("no trust bypass or unsupported bare contradiction tactic",!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b|implemented_by|warningAsError\s+false/.test(input.source+"\n"+input.audit)));
 ok("strict local options",["set_option autoImplicit false","set_option Elab.async false"].every(x=>input.source.includes(x)&&input.audit.includes(x)));
 const args="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent";
 for(const name of ["ActualElevenOlderMiddleEight.actual196_older_middle_forces_eight","ActualElevenFirstMinimumWidth.actual196_first_older_width_sixteen","ActualElevenOlderThirdGrowingSixth.actual196_older_third_growing_sixth"]){
  const matches=[...input.proof.matchAll(new RegExp(name.replaceAll(".","\\.")+"\\s+([^\\n]+)","g"))];
  ok("one exact same24 call "+name,matches.length===1&&matches[0][1].trim()===args);
 }
 ok("no free older-family premise",s[0].groups.every(g=>!g.includes("[4,11,15")&&!g.includes("[4,14,2")));
 ok("middle is excluded using r8 against actual r6",input.proof.includes("have hEight := hMiddle.2 hMiddlePrefix")&&input.proof.includes("intro hrSix hD5")&&ps.result.includes("→ r = 8"));
 ok("first actual width uses same current guard",input.proof.includes("(hFirstAll.2 hrSix hD5 hFirst).2")&&f.result.includes("13 ≤ C ∧ 16 ≤ L"));
 ok("third actual width uses same current guard",input.proof.includes("hAll.2 hrSix hD5 hThird")&&t.result.includes("13 ≤ N ∧ 17 ≤ L"));
 ok("third selected existential retains full row before M",input.proof.includes("j, k, J, K, _hRows,\n      m, N, _hm, _hKN, _hLN, _hN13, hL17, _hRest"));
 ok("exhaustive original older split reused",input.proof.includes("hParent.2.2")&&input.proof.includes("rcases hBranches with hFirst | hOlder")&&input.proof.includes("rcases hPairs with ⟨hMiddlePrefix, _⟩ | ⟨hThirdPrefix, _⟩"));
 ok("both remaining prefixes returned",input.proof.includes("exact ⟨hL16, hSplit, hThirdWidth⟩"));
 ok("primary composition has no fresh canonical selection",!input.proof.includes("canonical_exists"));
 ok("direct caller constructs five actual predecessors", (input.direct_proof.match(/canonical_exists/g)||[]).length===5&&(input.direct_proof.match(/orbit_positive 196 \(by decide\)/g)||[]).length===5);
 for(const [row,width,time,h]of[["c","C",5,"hc"],["b","B",4,"hb"],["f","U",3,"hf"],["a","V",2,"ha"],["e","W",1,"he"]])
  ok("same exact ordinary196 canonical "+row,input.direct_proof.includes("obtain ⟨"+row+", "+width+", "+h+"⟩ :=\n    canonical_exists (orbit 196 (t-"+time+"))"));
 for(const[j,n]of[1,7,15,11,6,14].entries())
  ok("direct prefix coordinate "+j,input.direct_proof.includes("change columnSum d L "+j+" = "+n+" at h"+j)&&input.direct_proof.includes("w["+j+"]!"));
 ok("direct call fixes r6 without adding caller hypothesis",input.direct_proof.includes("t c b f a e d C B U V W L 6 hc hb hf ha he hd hL (by decide) (by decide) hFive"));
 ok("actual sixth column used",input.direct_proof.includes("have hResult := hAll.2 rfl h5"));
 ok("same constructed c/C returned",input.direct_proof.includes("exact ⟨hResult.1, c, C, hc, hLC, hResult.2⟩"));
 ok("full earlier width relation projected",input.direct_proof.includes("have hOlder := hAll.1.1")&&input.direct_proof.includes("⟨_hClock, _hHolder, hLC, _hClock5, _hQuad⟩ := hOlder.1.1"));
 ok("core existence and positivity APIs supplied",input.foundation.includes("theorem canonical_exists")&&input.foundation.includes("theorem orbit_positive"));
 for(const n of names)ok("exact imported audit endpoint "+n,input.audit.includes("exact P196.Direct196Nongrowth.ActualElevenCurrentSixMinimumWidth."+n));
 ok("two primary axiom prints per file",(input.source.match(/#print axioms /g)||[]).length===2&&(input.audit.match(/#print axioms /g)||[]).length===2);
 return {schema:"p196-current-six-minimum-width-author-review.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",passed:checks.length,failed:0,checks,source:H.textPin(input.source),audit:H.textPin(input.audit),arguments:s.map(d=>d.args),public_argument_counts:[24,6],whole_parent_preserved:true,source_suppliers:input.source_pins,claim:"Actual ordinary196 current prefix[1,7,15,11,6,14] with L>=6 forces L>=16 and a SAME canonical five-step-earlier row in the first or third prefix family; the third family requires L>=17. Full24 endpoint preserves the entire middle parent; full6 endpoint constructs previous rows internally.",native:0,host:false,conjecture:"UNDECIDED"};
}
