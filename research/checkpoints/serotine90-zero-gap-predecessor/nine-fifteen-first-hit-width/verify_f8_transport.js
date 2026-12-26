function verifyF8CompletionPacket(P) {
 const checks=[];const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const oldName="actual196_nine_prefix_four_f8_minimum_gap_nine_branch";
 const newName="actual196_nine_prefix_four_f8_completion_checkpoint";
 ck("six exact artifact readbacks",Object.values(P.readbacks).every(Boolean));
 ck("all six complete inverses",P.inverse.files.length===6&&P.inverse.files.every(f=>f.before===f.forward.before&&f.after===f.forward.after&&f.after===f.inverse.before&&f.before===f.inverse.after));
 ck("inverse source identities",P.inverse.files[0].after===P.transport&&P.inverse.files[1].before===P.parent&&P.inverse.files[1].after===P.caller);
 ck("entire old25 header and output retained",P.callerHeader.startsWith(P.oldHeader.replace("theorem "+oldName,"theorem "+newName)));
 ck("original17 plus8 full argument order",JSON.stringify(P.callerAPI.endpoints[0].argument_order)===JSON.stringify(["k","hk","d","p","L","j","v","hcan","hrep","hj0","h0","h1","h2","hpre","hfour","hLcentre","hgap","hc0","hc1","hc2","hsmall","hF","h9","hstrip","hE"]));
 ck("full25 audit type exact",P.callerAudit.includes(P.callerHeader.replace("theorem "+newName,"example")));
 ck("full25 audit applies all tail premises",P.callerAudit.includes("hc0 hc1 hc2 hsmall hF h9 hstrip hE"));
 ck("full11 transport argument order",JSON.stringify(P.transportAPI.endpoints[0].argument_order)===JSON.stringify(["n","d","p","L","hcan","hrep","hpNG","hc0","hc1","hc2","hsmall"]));
 ck("full11 audit type exact",P.transportAudit.includes(P.transportAPI.endpoints[0].full_type.replace("theorem f8_final_low_seven_step_palindrome","example")));
 ck("full11 audit fully applied",P.transportAudit.includes("n d p L hcan hrep hpNG hc0 hc1 hc2 hsmall"));
 ck("Foundation-only transport",JSON.stringify([...P.transport.matchAll(/^import ([\w.]+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 ck("six explicit pair-state equalities",Array.from({length:6},(_,i)=>P.transport.includes("have h"+(i+1)+" : iterPairs p L "+(i+1)+" =")).every(Boolean));
 ck("first actual width pNG",P.transport.includes("have hwP : nextWidth p L = L := by simp [nextWidth, hpNG]"));
 ck("intermediate widths not guessed",P.transport.includes("let X := nextWidth T L")&&P.transport.includes("let N := nextWidth g X"));
 ck("three late actual width equalities",P.transport.includes("have hwE : nextWidth e N = N")&&P.transport.includes("have hwH : nextWidth (nextColumns e N) N = N")&&P.transport.includes("have hwK : nextWidth (nextColumns (nextColumns e N) N) N = N"));
 ck("depth6 final row exact",P.transport.includes("have h6 : iterPairs p L 6 =\n      (N, nextColumns (nextColumns (nextColumns e N) N) N)"));
 ck("single accepted palindrome extraction",(P.transport.match(/  exact iterPairs_low_palindrome /g)||[]).length===1&&P.transport.includes("iterPairs_low_palindrome n d p L 6 hcan hrep hlow"));
 ck("same-depth low premise",P.transport.includes("simpa only [h6] using hsmall"));
 ck("old actual entry called once",(P.caller.match(/    actual196_nine_prefix_four_f8_minimum_gap_nine_branch\n/g)||[]).length===1);
 ck("pNG obtained from old result",P.caller.includes("obtain ⟨hp, hpNG, hwP, hEntry, hNine⟩")&&P.caller.includes("(orbit 196 k) d p L hcan hrep hpNG hc0 hc1 hc2 hsmall"));
 ck("numeric time concatenation uses accepted orbit_add",P.caller.includes("simpa only [← LychrelCertificates.orbit_add] using hlocal"));
 ck("checkpoint imported once",(P.caller.match(/actual196_seven_step_palindrome_checkpoint k hpal/g)||[]).length===1);
 ck("no new caller time or least-time premise",!P.callerHeader.includes("hfirst")&&!P.callerHeader.includes("hcurrent")&&!P.callerHeader.includes("τ"));
 ck("earlier row is universally quantified",P.callerHeader.includes("(∀ (s : Nat → Nat) (S : Nat),\n        Admissible S s → S = 2*j+13 → s 0 = 2 →\n        value s S = orbit 196 (k-4) → 18 ≤ j)"));
 ck("no earlier-row existence assertion",!P.callerHeader.includes("∃"));
 ck("old p3 alternatives retained",P.callerHeader.includes("(p 3 = 4 ∧ carry p 4 = 0) ∨ (p 3 = 9 ∧ carry p 4 = 1)"));
 ck("all old outputs returned in original order",P.caller.includes("refine ⟨hp, hpNG, hwP, hEntry, hNine, hpal, hk104, hlower, ?_⟩"));
 ck("conditional width theorem consumes precise same-time value",P.caller.includes("k j S s hpal hs hwidth hs0 hvalue"));
 ck("no forbidden proof syntax",![P.transport,P.caller].some(s=>/\b(sorry|admit|axiom|native_decide|elab|unsafe|implemented_by)\b/.test(s)));
 ck("no finite trajectory recomputation",!P.transport.includes("by decide")&&!P.caller.includes("by decide"));
 const trace=[
 {depth:0,width:"L",row:"p"},
 {depth:1,width:"L",row:"T",reason:"hpNG"},
 {depth:2,width:"X",row:"g",reason:"actual nextWidth T L"},
 {depth:3,width:"N",row:"e",reason:"actual nextWidth g X"},
 {depth:4,width:"N",row:"nextColumns e N",reason:"hc0"},
 {depth:5,width:"N",row:"nextColumns (nextColumns e N) N",reason:"hc1"},
 {depth:6,width:"N",row:"nextColumns (nextColumns (nextColumns e N) N) N",reason:"hc2"}
 ];
 ck("no unprovided T or g clock in transport",!P.transport.includes("carry T L =")&&!P.transport.includes("carry g X ="),trace);
 return {schema:"p196-f8-completion-author-verification-v1",status:"SOURCE_ONLY_NATIVE_PENDING",checks,pass_count:checks.length,all_pass:checks.every(x=>x.pass),symbolic_trace:trace,native:false};
}
