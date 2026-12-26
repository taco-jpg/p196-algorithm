function verifyFirstHitOuterTwoPacket(P) {
  const checks=[];
  const check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  function splitHeader(h) {
    let depth=0, split=-1;
    for(let i=0;i<h.length;i++){if(h[i]==="(")depth++;else if(h[i]===")")depth--;else if(h[i]===":"&&depth===0){split=i;break;}}
    if(split<0)throw Error("missing outer type separator");
    const binders=[];let start=-1;depth=0;
    for(let i=0;i<split;i++){if(h[i]==="("){if(depth===0)start=i+1;depth++;}else if(h[i]===")"){depth--;if(depth===0){const s=h.slice(start,i);const c=s.indexOf(":");binders.push(...s.slice(0,c).trim().split(/\s+/));}}}
    return {inputs:h.slice(0,split),result:h.slice(split+1),binders};
  }
  check("generic readback",P.readbacks.generic);
  check("actual readback",P.readbacks.actual);
  check("four ancillary readbacks",Object.values(P.readbacks.ancillary).every(Boolean));
  check("six full forward and inverse substitutions",P.inverse.files.length===6&&P.inverse.files.every(f=>f.forward.before===f.before&&f.forward.after===f.after&&f.inverse.before===f.after&&f.inverse.after===f.before));
  check("inverse binds selected generic",P.inverse.files[0].after===P.generic);
  check("inverse binds selected actual",P.inverse.files[1].before===P.parent&&P.inverse.files[1].after===P.actual);
  const old=splitHeader(P.parentHeader),fresh=splitHeader(P.actualHeader);
  check("original twelve inputs retained in order",old.binders.length===12&&JSON.stringify(fresh.binders.slice(0,12))===JSON.stringify(old.binders));
  check("five explicit first-hit inputs",JSON.stringify(fresh.binders.slice(12))===JSON.stringify(["τ","hτ","hcurrent","hfirst","hpal"]));
  check("full seventeen inputs",fresh.binders.length===17);
  check("complete parent result retained byte-for-byte",fresh.result.startsWith(old.result));
  check("86 prior bindings preserved",P.bindings.length===86&&new Set(P.bindings).size===86);
  const joined=P.bindings.join(",");
  check("identical obtain and return order",P.actual.includes("obtain ⟨"+P.bindingsText+"⟩ :=")&&P.actual.includes("refine ⟨"+P.bindingsText+", ?_⟩"));
  check("actual parent called exactly once",(P.actual.match(/    actual196_residual_third_growth_nine_prefix\n/g)||[]).length===1);
  check("no copied parent prefix proof",!P.actual.includes("have hBPrefix"));
  check("parent p3-nine guard retained",fresh.result.includes("carry b B = 0 → p 1 = 9 → carry s S = 0 → p 3 = 9 →"));
  check("new implication has only three local guards",fresh.result.endsWith("(carry b B = 0 → p 1 = 9 → carry s S = 0 →\n            104 ≤ k ∧ value s S = orbit 196 (τ-10) ∧\n            S = 2*j+13 ∧ 18 ≤ j)"));
  check("correct s actual value retained",old.result.includes("value s S = orbit 196 (k-4)"));
  check("r paired value separately retained",old.result.includes("value r R = orbit 196 (k-3)"));
  check("actual width explicitly transports S=R",P.actual.includes("have hSR : S = R := hThird.2"));
  check("full generic four public headers",P.genericAPI.endpoints.length===4&&P.genericAPI.endpoints.every(e=>P.generic.includes(e.full_type+" := by")));
  check("generic full argument counts",JSON.stringify(P.genericAPI.endpoints.map(e=>splitHeader(e.full_type).binders.length))===JSON.stringify([4,2,9,13]));
  check("generic audits fully apply every argument",P.genericAPI.endpoints.every(e=>P.genericAudit.includes(e.name+" "+e.args.join(" "))));
  check("actual full header and full audit match",P.actual.includes(P.actualHeader+" := by")&&P.actualAudit.includes(P.actualHeader.replace("theorem actual196_residual_third_growth_first_hit_marker_bound","example")));
  check("actual audit applies seventeen arguments",P.actualAudit.includes("k d p L j hcan hrep hj hgeom hhead hNines hTail τ hτ hcurrent hfirst hpal"));
  check("only ordinary proof syntax",![P.generic,P.actual].some(s=>/\b(sorry|admit|axiom|native_decide|elab|unsafe|implemented_by)\b/.test(s)));
  check("finite guard is through110 exactly",P.finite110.includes("no_palindrome_through_110 (k : Nat) (hk : k ≤ 110)")&&P.generic.includes("no_palindrome_through_110 (k+7) hle hpal"));
  check("existing public orbit monotonicity reused",P.eight.includes("theorem orbit_mono (n a b : Nat) (h : a ≤ b)")&&P.generic.includes("Agent119.EightFamilies.orbit_mono 196 100 (k-4)"));
  check("existing N100 equality reused",P.generic.includes("[Agent124.Forward.orbit196_100]"));
  const n=BigInt(P.forward100.match(/def N100 : Nat := (\d+)/)[1]),limit=4n*10n**46n;
  check("new closed decimal comparison",limit<n,{limit:String(limit),N100:String(n),margin:String(n-limit)});
  const js=Array.from({length:18},(_,j)=>({j,S:2*j+13,exponent:2*j+12,upper:String(4n*10n**BigInt(2*j+12)),belowN100:4n*10n**BigInt(2*j+12)<n}));
  check("all j from0 through17 covered",js.every(x=>x.exponent<=46&&x.belowN100),js);
  check("monotone powers used in general Lean proof",P.generic.includes("Nat.pow_le_pow_right (by decide) hexponent")&&P.generic.includes("Nat.mul_le_mul_left 4 hpower"));
  check("symmetry obtains the last coefficient",P.generic.includes("hs.2.2.2.1 (S-1)")&&P.generic.includes("value s S < 4 * 10 ^ (S-1)"));
  check("all-pair-coefficient bound retained",P.generic.includes("∀ i, i < S → s i ≤ 18"));
  check("explicit time shift retained",P.generic.includes("have hfinish : k+7 = τ+1")&&P.generic.includes("have hshift : k-4 = τ-10"));
  check("global completion not inferred from local12",fresh.binders.includes("hpal")&&fresh.binders.includes("hfirst"));
  check("no accepted trajectory decision copied",!P.generic.includes("noPalindromeFor")&&!P.generic.includes("by decide\n\ndef d100"));
  return {schema:"p196-first-hit-outer-two-author-verification-v1",status:"SOURCE_ONLY_NATIVE_PENDING",native:false,checks,pass_count:checks.length,all_pass:checks.every(x=>x.pass)};
}
