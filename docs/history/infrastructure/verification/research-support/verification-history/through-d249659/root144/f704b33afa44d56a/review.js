"use strict";
/* Pure source/API review. This program does not invoke Lean, evaluate old
   certificates, read objects, or establish native acceptance. */
function review(I) {
  const pin = new Function(I.integrity.body + "; return pin;")();
  const checks=[];
  const need=(ok,id,detail)=>checks.push({id,pass:!!ok,detail});
  const eq=(a,b,id,detail)=>need(JSON.stringify(a)===JSON.stringify(b),id,detail);
  const ws=s=>s.replace(/\s+/g," ").trim();
  const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim();
  const S=I.source.body,A=I.audit.body,X=I.imported_audit.body,P=I.parent.body;
  const ns="DecimalTerminalPrefixCylinderAncestry";
  const names=["terminalBit_actual","growInvClosed_sound","rootsInvClosed_flat_sound","rootsInvClosed_growth_sound","actual_prefix_inverse_closed"];
  function block(s,kind,name){
    const start=s.indexOf(kind+" "+name+" ");
    if(start<0)throw Error("Missing "+kind+" "+name);
    let end=s.length;
    for(const re of [/^theorem /gm,/^def /gm,/^#print /gm,/^end /gm]){
      re.lastIndex=start+kind.length+name.length+2;
      const m=re.exec(s);if(m)end=Math.min(end,m.index);
    }
    return clean(s.slice(start,end));
  }
  const ren=s=>s.replace(/\bactual_prefix_inverse\b/g,"actual_prefix_inverse_closed")
    .replace(/\brootsInv_flat_sound\b/g,"rootsInvClosed_flat_sound")
    .replace(/\brootsInv_growth_sound\b/g,"rootsInvClosed_growth_sound")
    .replace(/\bgrowInv_sound\b/g,"growInvClosed_sound")
    .replace(/\brootsInv\b/g,"rootsInvClosed").replace(/\bgrowInv\b/g,"growInvClosed");
  for(const key of ["source","audit","imported_audit","parent","parent_receipt","official_list_lemmas","integrity"]){
    const r=I[key],q=pin(r.body);
    eq(q,r.pin,"pin:"+key,"Exact UTF-8 bytes, SHA256 and Git blob identity.");
  }
  eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.DigitCarry.PrefixCylinderAncestry"],"import:source","Sole original supplier import.");
  for(const [label,t]of [["full",A],["imported",X]])eq([...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.DigitCarry.TerminalPrefixCylinderAncestry"],"import:"+label,"Audit imports only the selected candidate.");
  eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names,"theorem_order","Exactly the five declared theorem interfaces.");
  eq([...S.matchAll(/^def (\w+)/gm)].map(m=>m[1]),["terminalBit","growInvClosed","rootsInvClosed"],"definition_order","Three computational definitions; no expanded history predicate.");
  need(S.includes("namespace "+ns)&&S.trim().endsWith("end "+ns),"namespace","Candidate namespace opens and closes literally.");
  for(const [label,t]of [["source",S],["full_audit",A],["imported_audit",X]]){
    eq([...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names.map(n=>label==="source"?n:ns+"."+n),"prints:"+label,"All five endpoints printed once in fixed order.");
    need(!/\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(clean(t).replace(/^#print axioms .*$/gm,"")),"no_holes:"+label,"No proof hole, added axiom, unsafe replacement, or native_decide.");
  }
  eq((A.match(/^example /gm)||[]).length,5,"full_audit:count","Five full theorem assertions.");
  eq((X.match(/^example /gm)||[]).length,0,"imported_audit:count","Separate imported audit contains only import and five axiom queries.");
  const examples=[...A.matchAll(/^example ([\s\S]*?)(?=^example |^#print axioms |$(?![\s\S]))/gm)].map(m=>m[1].trim());
  eq(examples.length,5,"full_audit:parsed_count","Complete example blocks extracted without colon parsing.");
  const args=["d K i hd hi hend","d K i n hd hi hend","v d K n hd hn hk hz","v d K n hd hn hk hg","v d e K J n hd he hn hk"];
  for(let i=0;i<names.length;i++){
    const b=block(S,"theorem",names[i]);
    const h=b.slice(("theorem "+names[i]+" ").length,b.indexOf(":= by")).trim();
    const e=examples[i]||"",split=e.indexOf(":= by");
    eq(ws(e.slice(0,split)),ws(h),"type:"+names[i],"Full quantified source header equals the full audit header.");
    eq(ws(e.slice(split+5)),ws("by\n  exact "+ns+"."+names[i]+" "+args[i]),"call:"+names[i],"Audit applies the exact endpoint with the complete argument list.");
    need(!/\b(False|Palindrome|orbit|100|196)\b/.test(h),"scope:"+names[i],"General canonical transition interface; no orbit exclusion, late threshold, or occurrence claim.");
  }
  eq(ws(block(S,"def","terminalBit")),ws("def terminalBit (p b : Nat) : Bool := (List.range 2).any fun z => decide ((p+z)/10=b)"),"terminal_definition","Existential terminal carry is a bit with the exact floor equation.");
  const oldGrow=ren(block(P,"def","growInv")).replace("| [] => [[]]","| [] => if terminalBit p b then [[]] else []");
  eq(ws(block(S,"def","growInvClosed")),ws(oldGrow),"grow_definition_delta","The original growing enumerator differs only at the empty suffix.");
  eq(ws(block(S,"def","rootsInvClosed")),ws(ren(block(P,"def","rootsInv"))),"roots_definition_delta","Both flat and growth alternatives, first-column range, and positive-head filter remain literal.");
  const oldProof=ren(block(P,"theorem","growInv_sound"));
  const changed=oldProof.replace("| zero => simp [cols,growInvClosed]","| zero =>\n    have ht := terminalBit_actual d K i hd hi (by omega)\n    simp [cols,growInvClosed,ht]");
  need(changed!==oldProof,"grow_sound:replacement_unique","The explicit original empty-suffix branch was found.");
  eq(ws(block(S,"theorem","growInvClosed_sound")),ws(changed),"grow_sound:base_only","Complete induction proof equals the original after the disclosed terminal-base change and function rename.");
  for(const[a,b]of [["rootsInv_flat_sound","rootsInvClosed_flat_sound"],["rootsInv_growth_sound","rootsInvClosed_growth_sound"],["actual_prefix_inverse","actual_prefix_inverse_closed"]])
    eq(ws(block(S,"theorem",b)),ws(ren(block(P,"theorem",a))),"reuse:"+b,"Whole source proof is literal after the explicit identifier map.");
  const t=block(S,"theorem","terminalBit_actual");
  const anchors={
    own_bounds:"(hd : ∀ j,j<K → d j≤9) (hi : 1≤i) (hend : i≤K)",
    reflected_index:"have hm : K-1-(i-1)=K-i := by omega",
    same_reflection:"have hs : q (i-1)=q (K-i)",
    symmetry_api:"exact columnSum_symmetric d K (i-1) (by omega)",
    actual_bit_bound:"carry_bounded q K (columnSum_bounded d K hd) (K-i) (by omega)",
    successor_index:"have hh : K-i+1=K+1-i := by omega",
    list_any:"apply List.any_eq_true.mpr",
    physical_witness:"refine ⟨carry q (K-i),List.mem_range.mpr (by omega),?_⟩",
    boolean_coercion:"simp only [decide_eq_true_eq]",
    carry_equation:"rw [hs,← hh]\n  rfl"
  };
  for(const[k,v]of Object.entries(anchors))need(ws(t).includes(ws(v)),"terminal_proof:"+k,"Exact candidate proof anchor for the same-row terminal identity.");
  need(I.official_list_lemmas.body.includes("theorem any_eq_true {l : List α} : l.any p = true ↔ ∃ x, x ∈ l ∧ p x"),"official_List_any","Pinned Lean 4.19.0 API supports the exact existential constructor.");
  eq(I.official_list_lemmas.url,"https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Init/Data/List/Lemmas.lean","official_List_version","Versioned original Lean source, not an unpinned current API.");
  const g=block(S,"theorem","growInvClosed_sound"),r=block(S,"theorem","rootsInvClosed_growth_sound"),f=block(S,"theorem","rootsInvClosed_flat_sound"),a=block(S,"theorem","actual_prefix_inverse_closed");
  for(const[k,v]of Object.entries({
    same_low:"(q i+c i)/10=c (i+1)",
    same_far:"(q (i-1)+c (K-i))/10=c (K+1-i)",
    same_emission:"(q i+c i)%10+(q (i-1)+c (K-i))%10",
    coefficient_bound:"change q i≤18 at hq",
    recursive_width:"have hnext := ih (i+1) (by omega) (by omega)"
  }))need(g.includes(v),"grow_induction:"+k,"Original physical equations retained, including correlated carries and width guard.");
  need(r.includes("q 0%10+1")&&r.includes("refine ⟨q 0,by omega,?_⟩"),"outer_growth","Exceptional outer coefficient 10 is retained by the full q0 range.");
  need(f.includes("flatInv_sound d K 0 n")&&f.includes("Or.inl h"),"flat_route","The entire original flat alternative remains.");
  need(a.includes("canonical_unique _ e (output (columnSum d K)) J K he hy")&&a.includes("canonical_unique _ e (extended (columnSum d K) K) J (K+1) he hy"),"actual_same_row","Canonical uniqueness uses the same source and output values in both modes.");
  need(a.includes("actual_flat_columns v d e K hd he hz")&&a.includes("actual_growing_columns v d e K hd he hg"),"actual_columns","All finite columns transfer through the existing actual-row equations.");
  const table=[];
  for(let p=0;p<=18;p++)for(let b=0;b<2;b++){
    const witnesses=[0,1].filter(z=>Math.floor((p+z)/10)===b);
    table.push({p,b,witnesses});
  }
  need(table.every(x=>x.witnesses.length>0 === (x.p<9?x.b===0:x.p===9?true:x.b===1)),"terminal_scalar:domain","For p<=18 the terminal truth table preserves both p=9 cases and only the required ordinary carry side.");
  eq(table.filter(x=>x.p===9),[{p:9,b:0,witnesses:[0]},{p:9,b:1,witnesses:[1]}],"terminal_scalar:neutral9","Neither neutral-nine terminal choice is discarded.");
  need(I.parent_receipt.body.includes("Exact 23 source/olean dependency pairs preserved."),"historical_receipt:pair_count","Original receipt reports 23 preserved pairs; this review does not recreate their inventory.");
  need(I.parent_receipt.body.includes("2023f030656d2bcfd9d59011297d9c9a6ed1f600 P196/DigitCarry/PrefixCylinderAncestry.lean"),"historical_receipt:parent","Exact original PrefixCylinder source is identified by the prior accepted receipt.");
  need(I.parent_receipt.body.includes("separate imported 30-endpoint allowed-axiom audit")&&!I.parent_receipt.body.includes("four-stage"),"historical_receipt:qualification","Historical three-action qualification remains historical; no new four-gate acceptance is imputed.");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.terminal-prefix.distinct-static-review.v1",status:failed.length?"FINDING":"PASS_SOURCE_API_NATIVE_NOT_RUN",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,terminal_scalar_rows:table,scope:{source_only:true,native_actions:0,old_certificate_evaluations:0,provider_objects_read:0,repository_refs_changed:0,closure23_inventory_verified:false},failed};
}
if(typeof module!=="undefined")module.exports={review};
