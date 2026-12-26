{
  "schema": "p196.skew-nine-namespace-repair.independent-helpers.v1",
  "check_function": "function(x,P,E){const checks=[],ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name)},same=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;for(const[k,r]of Object.entries(x.records))ck(\"hash:\"+k,same(P(r.raw),r.pin),r.pin);const old=x.records.old.raw,now=x.records.current.raw,d=JSON.parse(x.records.delta.raw),i=JSON.parse(x.records.intake.raw),log=x.records.log.raw,op=d.operation;ck(\"old_pin\",same(d.original_source,x.records.old.pin));ck(\"current_pin\",same(d.current_source,x.records.current.pin));ck(\"intake_old\",same(i.original_source,x.records.old.pin));ck(\"intake_current\",same(i.source,x.records.current.pin));ck(\"delta_pin\",same(i.delta,x.records.delta.pin));ck(\"log_pin\",same(i.original_error_log,x.records.log.pin));ck(\"exact_removed_line\",op.before===\"open SevenColumnProjection\\n\"&&op.after===\"\");ck(\"exact_site\",old.slice(op.character_offset,op.character_offset+op.before.length)===op.before);ck(\"unique_removed_line\",old.split(op.before).length===2);ck(\"forward_raw\",old.slice(0,op.character_offset)+op.after+old.slice(op.character_offset+op.before.length)===now);ck(\"reverse_raw\",now.slice(0,op.character_offset)+op.before+now.slice(op.character_offset+op.after.length)===old);ck(\"exact_byte_delta\",x.records.old.pin.bytes-x.records.current.pin.bytes===27);for(const pat of [\"^import .+$\",\"^set_option .+$\",\"^#print axioms .+$\"]){ck(\"preserved_lines:\"+pat,JSON.stringify(old.match(new RegExp(pat,\"gm\"))||[])===JSON.stringify(now.match(new RegExp(pat,\"gm\"))||[]));}ck(\"single_foundation_import\",(now.match(/^import .+$/gm)||[]).join(\"\\n\")===\"import P196.Foundations.LychrelDigitSums\");ck(\"one_print\",(now.match(/^#print axioms .+$/gm)||[]).join(\"\\n\")===\"#print axioms skew_nine_impossible\");ck(\"two_declarations\",(now.match(/^(?:private )?theorem /gm)||[]).length===2);for(const r of d.all_two_proof_declarations_exact){const a=E(old,r.name),b=E(now,r.name);ck(\"whole_declaration:\"+r.name,a.text===b.text);ck(\"delta_span:\"+r.name,a.text===r.complete_body);ck(\"span_pin:\"+r.name,same(P(a.text),r.complete_body_pin));ck(\"header:\"+r.name,a.text.split(\" := by\")[0]===b.text.split(\" := by\")[0]);}ck(\"no_removed_namespace_remaining\",!now.includes(\"SevenColumnProjection\"));ck(\"foundation_pin\",same(P(x.foundation.raw),x.foundation.pin));ck(\"foundation_no_removed_namespace\",!x.foundation.raw.includes(\"SevenColumnProjection\"));for(const n of [\"Lychrel196\",\"DecimalDigits\",\"FoldedDecimal\",\"NormalizationBridge\"])ck(\"opened_namespace_defined:\"+n,new RegExp(\"^namespace \"+n+\"$\",\"m\").test(x.foundation.raw));ck(\"one_original_error\",(log.match(/error:/g)||[]).length===1);ck(\"original_exact_error\",log.includes(\"Actual196OverflowSkewNine.lean:14:5: error: unknown namespace 'SevenColumnProjection'\"));ck(\"original_printed_axioms\",log.includes(\"depends on axioms: [propext, Quot.sound]\"));ck(\"no_original_sorryAx\",!log.includes(\"sorryAx\"));ck(\"target_regex_clear\",!/\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/m.test(now));return{checks,counts:{data:checks.length,passed:checks.length,failed:0}};}",
  "extract_function": "function(raw,name,index=0){const hits=[...raw.matchAll(new RegExp(\"^(?:private )?(?:def|theorem|structure|abbrev) \"+name+\"(?=[\\\\s(:])\",\"gm\"))];if(!hits[index])throw Error(name);const start=hits[index].index,tail=raw.slice(start+1),endHit=/\\n(?:private )?(?:def|theorem|structure|abbrev|instance|end|namespace|#print)\\b/.exec(tail),end=endHit?start+1+endHit.index+1:raw.length;return{start,end,text:raw.slice(start,end)};}",
  "pin_function": "function(raw){const F=k=>Function(\"return (\"+load(k)+\")\")(),utf8=F(\"DataUtf8Function\"),b=utf8(raw),h=utf8(\"blob \"+b.length+\"\\0\"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F(\"DataSha1BytesFunction\")(all),sha256:F(\"DataSha256BytesFastFunction\")(b),bytes:b.length,mode:292};}",
  "codec_bundle": {
    "blob": "c730c21af7cff9de7ddbd667d6105909d6e1e3d0",
    "sha256": "61f7d7ab76d8f29177d16451b1520c34011e98013debde6fbe7c5d70a397cec3",
    "bytes": 11407
  },
  "inputs": {
    "old": {
      "raw": "import P196.Foundations.LychrelDigitSums\n\n/-!\n# A mixed nine-port cannot occur across two genuine folded rows\n\nThis is a whole-row physical carry obstruction. The later A0 consumer\nsupplies the same actual fourth and third predecessors for r and q.\nNo spatial substring is identified with a separate orbit value.\n-/\n\nnamespace Actual196OverflowSkewNine\n\nopen Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\nopen SevenColumnProjection\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\n\nprivate theorem skew_step\n    (r q : Nat → Nat) (M i : Nat)\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\n    (hcr : carry r M = 1)\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\n    (hi : i + 1 < M)\n    (hv : r i = 9)\n    (hrl : carry r (i + 1) = 0)\n    (hrh : carry r (M - i) = 1)\n    (hql : carry q (i + 1) = 1)\n    (hqh : carry q (M - i) = 1) :\n    r (i + 1) = 9 ∧\n      carry r (i + 1 + 1) = 0 ∧\n      carry r (M - (i + 1)) = 1 ∧\n      carry q (i + 1 + 1) = 1 ∧\n      carry q (M - (i + 1)) = 1 := by\n  have hprev := (folded_carry_transition r M i (by omega) hr.2.2.2.1).2\n  have hrlow := (folded_carry_transition r M (i + 1) hi hr.2.2.2.1).1\n  have hqt := folded_carry_transition q (M + 1) (i + 1)\n    (by omega) hq.2.2.2.1\n  have he := next_column_overflow_interior r M (i + 1)\n    (by omega) hi hr.2.2.2.1 hcr\n  have hbr := carry_bounded r M hr.2.2.1 (M - 1 - i) (by omega)\n  have hbq := carry_bounded q (M + 1) hq.2.2.1\n    (M - (i + 1)) (by omega)\n  have hx := hr.2.2.1 (i + 1) hi\n  rw [hv,hrh] at hprev\n  rw [hrl] at hrlow\n  rw [show M + 1 - (i + 1) = M - i by omega,\n    show M + 1 - 1 - (i + 1) = M - (i + 1) by omega,\n    hql,hqh] at hqt\n  rw [show i + 1 - 1 = i by omega,\n    show M - (i + 1) + 1 = M - i by omega,\n    hv,hrl,hrh,hrow (i + 1) (by omega)] at he\n  have hrin : carry r (M - (i + 1)) = 1 := by\n    have hsame : M - (i + 1) = M - 1 - i := by omega\n    rw [hsame]\n    omega\n  rw [hrin] at he\n  have hqv : q (i + 1) = 9 := by omega\n  have hrv : r (i + 1) = 9 := by omega\n  have hrl' : carry r (i + 1 + 1) = 0 := by omega\n  have hql' : carry q (i + 1 + 1) = 1 := by omega\n  have hqh' : carry q (M - (i + 1)) = 1 := by omega\n  exact ⟨hrv,hrl',hrin,hql',hqh'⟩\n\n/-- The same reflected carry sequence must reach its true terminal\nboundary. A skew nine-port cannot be continued by a complete overflowing\nsource whose next folded row has the indicated actual carries. -/\ntheorem skew_nine_impossible\n    (r q : Nat → Nat) (M i : Nat)\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\n    (hcr : carry r M = 1)\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\n    (hi : i < M)\n    (hv : r i = 9)\n    (hrl : carry r (i + 1) = 0)\n    (hrh : carry r (M - i) = 1)\n    (hql : carry q (i + 1) = 1)\n    (hqh : carry q (M - i) = 1) : False := by\n  have hrun : ∀ n, i + n < M →\n      r (i + n) = 9 ∧\n        carry r (i + n + 1) = 0 ∧\n        carry r (M - (i + n)) = 1 ∧\n        carry q (i + n + 1) = 1 ∧\n        carry q (M - (i + n)) = 1 := by\n    intro n\n    induction n with\n    | zero =>\n        intro _hn\n        simpa only [Nat.add_zero] using\n          (show r i = 9 ∧ carry r (i + 1) = 0 ∧\n            carry r (M - i) = 1 ∧ carry q (i + 1) = 1 ∧\n            carry q (M - i) = 1 from ⟨hv,hrl,hrh,hql,hqh⟩)\n    | succ n ih =>\n        intro hn\n        obtain ⟨hv',hrl',hrh',hql',hqh'⟩ := ih (by omega)\n        have hs := skew_step r q M (i + n) hr hq hcr hrow\n          (by omega) hv' hrl' hrh' hql' hqh'\n        simpa only [Nat.add_assoc] using hs\n  have hlast := hrun (M - 1 - i) (by omega)\n  have hindex : i + (M - 1 - i) + 1 = M := by omega\n  rw [hindex,hcr] at hlast\n  omega\n\n#print axioms skew_nine_impossible\n\nend Actual196OverflowSkewNine\n",
      "pin": {
        "blob": "b2e29982b4547681dc9069fab389560acd40d5bb",
        "sha256": "313ff6bc40d6414f53974a29b363c639c5299d6b69fed3919a953bcdbfe3b661",
        "bytes": 3769,
        "mode": 292
      },
      "readback": true
    },
    "current": {
      "raw": "import P196.Foundations.LychrelDigitSums\n\n/-!\n# A mixed nine-port cannot occur across two genuine folded rows\n\nThis is a whole-row physical carry obstruction. The later A0 consumer\nsupplies the same actual fourth and third predecessors for r and q.\nNo spatial substring is identified with a separate orbit value.\n-/\n\nnamespace Actual196OverflowSkewNine\n\nopen Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\n\nprivate theorem skew_step\n    (r q : Nat → Nat) (M i : Nat)\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\n    (hcr : carry r M = 1)\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\n    (hi : i + 1 < M)\n    (hv : r i = 9)\n    (hrl : carry r (i + 1) = 0)\n    (hrh : carry r (M - i) = 1)\n    (hql : carry q (i + 1) = 1)\n    (hqh : carry q (M - i) = 1) :\n    r (i + 1) = 9 ∧\n      carry r (i + 1 + 1) = 0 ∧\n      carry r (M - (i + 1)) = 1 ∧\n      carry q (i + 1 + 1) = 1 ∧\n      carry q (M - (i + 1)) = 1 := by\n  have hprev := (folded_carry_transition r M i (by omega) hr.2.2.2.1).2\n  have hrlow := (folded_carry_transition r M (i + 1) hi hr.2.2.2.1).1\n  have hqt := folded_carry_transition q (M + 1) (i + 1)\n    (by omega) hq.2.2.2.1\n  have he := next_column_overflow_interior r M (i + 1)\n    (by omega) hi hr.2.2.2.1 hcr\n  have hbr := carry_bounded r M hr.2.2.1 (M - 1 - i) (by omega)\n  have hbq := carry_bounded q (M + 1) hq.2.2.1\n    (M - (i + 1)) (by omega)\n  have hx := hr.2.2.1 (i + 1) hi\n  rw [hv,hrh] at hprev\n  rw [hrl] at hrlow\n  rw [show M + 1 - (i + 1) = M - i by omega,\n    show M + 1 - 1 - (i + 1) = M - (i + 1) by omega,\n    hql,hqh] at hqt\n  rw [show i + 1 - 1 = i by omega,\n    show M - (i + 1) + 1 = M - i by omega,\n    hv,hrl,hrh,hrow (i + 1) (by omega)] at he\n  have hrin : carry r (M - (i + 1)) = 1 := by\n    have hsame : M - (i + 1) = M - 1 - i := by omega\n    rw [hsame]\n    omega\n  rw [hrin] at he\n  have hqv : q (i + 1) = 9 := by omega\n  have hrv : r (i + 1) = 9 := by omega\n  have hrl' : carry r (i + 1 + 1) = 0 := by omega\n  have hql' : carry q (i + 1 + 1) = 1 := by omega\n  have hqh' : carry q (M - (i + 1)) = 1 := by omega\n  exact ⟨hrv,hrl',hrin,hql',hqh'⟩\n\n/-- The same reflected carry sequence must reach its true terminal\nboundary. A skew nine-port cannot be continued by a complete overflowing\nsource whose next folded row has the indicated actual carries. -/\ntheorem skew_nine_impossible\n    (r q : Nat → Nat) (M i : Nat)\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\n    (hcr : carry r M = 1)\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\n    (hi : i < M)\n    (hv : r i = 9)\n    (hrl : carry r (i + 1) = 0)\n    (hrh : carry r (M - i) = 1)\n    (hql : carry q (i + 1) = 1)\n    (hqh : carry q (M - i) = 1) : False := by\n  have hrun : ∀ n, i + n < M →\n      r (i + n) = 9 ∧\n        carry r (i + n + 1) = 0 ∧\n        carry r (M - (i + n)) = 1 ∧\n        carry q (i + n + 1) = 1 ∧\n        carry q (M - (i + n)) = 1 := by\n    intro n\n    induction n with\n    | zero =>\n        intro _hn\n        simpa only [Nat.add_zero] using\n          (show r i = 9 ∧ carry r (i + 1) = 0 ∧\n            carry r (M - i) = 1 ∧ carry q (i + 1) = 1 ∧\n            carry q (M - i) = 1 from ⟨hv,hrl,hrh,hql,hqh⟩)\n    | succ n ih =>\n        intro hn\n        obtain ⟨hv',hrl',hrh',hql',hqh'⟩ := ih (by omega)\n        have hs := skew_step r q M (i + n) hr hq hcr hrow\n          (by omega) hv' hrl' hrh' hql' hqh'\n        simpa only [Nat.add_assoc] using hs\n  have hlast := hrun (M - 1 - i) (by omega)\n  have hindex : i + (M - 1 - i) + 1 = M := by omega\n  rw [hindex,hcr] at hlast\n  omega\n\n#print axioms skew_nine_impossible\n\nend Actual196OverflowSkewNine\n",
      "pin": {
        "blob": "9753be69b98ed2486b981e19b78b1975f3b016d6",
        "sha256": "cc3f3d315c972d763c1441e270dc65855bdf6e270d342a40808bc5d75661d355",
        "bytes": 3742,
        "mode": 292
      },
      "readback": true
    },
    "intake": {
      "raw": "{\n  \"schema\": \"p196-skew-nine-namespace-repair-review-intake-v1\",\n  \"status\": \"MINIMAL_SOURCE_REPAIR_INDEPENDENT_AND_STRICT_PENDING\",\n  \"module\": \"P196.Actual196OverflowSkewNine\",\n  \"source\": {\n    \"blob\": \"9753be69b98ed2486b981e19b78b1975f3b016d6\",\n    \"sha256\": \"cc3f3d315c972d763c1441e270dc65855bdf6e270d342a40808bc5d75661d355\",\n    \"bytes\": 3742\n  },\n  \"original_source\": {\n    \"blob\": \"b2e29982b4547681dc9069fab389560acd40d5bb\",\n    \"sha256\": \"313ff6bc40d6414f53974a29b363c639c5299d6b69fed3919a953bcdbfe3b661\",\n    \"bytes\": 3769\n  },\n  \"delta\": {\n    \"blob\": \"7cdccd79e18914db75991533d744a360b483caad\",\n    \"sha256\": \"8578f9155b1c136abed36b6170aed3594aeacb1acad4420be68ed1780eec3077\",\n    \"bytes\": 5533\n  },\n  \"original_error_log\": {\n    \"blob\": \"d5b53945fa067f64cb9ceb91ce92e7410e8a8358\",\n    \"sha256\": \"31b0bf18ad8e999706ba8452331964a5b216b85129cdb8b87978b3ba1b1c7881\",\n    \"bytes\": 312\n  },\n  \"original_run\": 51953122505,\n  \"original_attempt\": 1,\n  \"imports\": [\n    \"P196.Foundations.LychrelDigitSums\"\n  ],\n  \"prints\": [\n    \"Actual196OverflowSkewNine.skew_nine_impossible\"\n  ],\n  \"changed_declarations\": 0,\n  \"removed_bytes\": 27,\n  \"scope\": \"Single unavailable, unused namespace-open deletion. Original theorem headers and both complete proof bodies are exact. No existing source/object admission; no original rerun.\",\n  \"request\": \"Independently verify complete reversible delta, exact proof/import/option/print preservation and original error binding.\",\n  \"Lean\": 0,\n  \"new_admissions\": 0,\n  \"decimal196_resolved\": false\n}\n",
      "pin": {
        "blob": "40e6b040f6e1cda03c4ef898145a38d7b1019690",
        "sha256": "616588e902b3771baffaf1d5aa93ca399cee8cead3dc4ec9003f5833d39af32f",
        "bytes": 1534,
        "mode": 292
      },
      "readback": true,
      "object": {
        "schema": "p196-skew-nine-namespace-repair-review-intake-v1",
        "status": "MINIMAL_SOURCE_REPAIR_INDEPENDENT_AND_STRICT_PENDING",
        "module": "P196.Actual196OverflowSkewNine",
        "source": {
          "blob": "9753be69b98ed2486b981e19b78b1975f3b016d6",
          "sha256": "cc3f3d315c972d763c1441e270dc65855bdf6e270d342a40808bc5d75661d355",
          "bytes": 3742
        },
        "original_source": {
          "blob": "b2e29982b4547681dc9069fab389560acd40d5bb",
          "sha256": "313ff6bc40d6414f53974a29b363c639c5299d6b69fed3919a953bcdbfe3b661",
          "bytes": 3769
        },
        "delta": {
          "blob": "7cdccd79e18914db75991533d744a360b483caad",
          "sha256": "8578f9155b1c136abed36b6170aed3594aeacb1acad4420be68ed1780eec3077",
          "bytes": 5533
        },
        "original_error_log": {
          "blob": "d5b53945fa067f64cb9ceb91ce92e7410e8a8358",
          "sha256": "31b0bf18ad8e999706ba8452331964a5b216b85129cdb8b87978b3ba1b1c7881",
          "bytes": 312
        },
        "original_run": 51953122505,
        "original_attempt": 1,
        "imports": [
          "P196.Foundations.LychrelDigitSums"
        ],
        "prints": [
          "Actual196OverflowSkewNine.skew_nine_impossible"
        ],
        "changed_declarations": 0,
        "removed_bytes": 27,
        "scope": "Single unavailable, unused namespace-open deletion. Original theorem headers and both complete proof bodies are exact. No existing source/object admission; no original rerun.",
        "request": "Independently verify complete reversible delta, exact proof/import/option/print preservation and original error binding.",
        "Lean": 0,
        "new_admissions": 0,
        "decimal196_resolved": false
      }
    },
    "delta": {
      "raw": "{\n  \"schema\": \"p196-skew-nine-namespace-repair-delta-v1\",\n  \"original_source\": {\n    \"blob\": \"b2e29982b4547681dc9069fab389560acd40d5bb\",\n    \"sha256\": \"313ff6bc40d6414f53974a29b363c639c5299d6b69fed3919a953bcdbfe3b661\",\n    \"bytes\": 3769\n  },\n  \"current_source\": {\n    \"blob\": \"9753be69b98ed2486b981e19b78b1975f3b016d6\",\n    \"sha256\": \"cc3f3d315c972d763c1441e270dc65855bdf6e270d342a40808bc5d75661d355\",\n    \"bytes\": 3742\n  },\n  \"original_compile_error\": {\n    \"blob\": \"d5b53945fa067f64cb9ceb91ce92e7410e8a8358\",\n    \"sha256\": \"31b0bf18ad8e999706ba8452331964a5b216b85129cdb8b87978b3ba1b1c7881\",\n    \"bytes\": 312\n  },\n  \"operation\": {\n    \"character_offset\": 418,\n    \"before\": \"open SevenColumnProjection\\n\",\n    \"after\": \"\"\n  },\n  \"complete_forward_exact\": true,\n  \"complete_reverse_exact\": true,\n  \"all_two_proof_declarations_exact\": [\n    {\n      \"name\": \"skew_step\",\n      \"original\": {\n        \"start\": 535,\n        \"end\": 2438\n      },\n      \"current\": {\n        \"start\": 508,\n        \"end\": 2411\n      },\n      \"complete_body\": \"private theorem skew_step\\n    (r q : Nat → Nat) (M i : Nat)\\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\\n    (hcr : carry r M = 1)\\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\\n    (hi : i + 1 < M)\\n    (hv : r i = 9)\\n    (hrl : carry r (i + 1) = 0)\\n    (hrh : carry r (M - i) = 1)\\n    (hql : carry q (i + 1) = 1)\\n    (hqh : carry q (M - i) = 1) :\\n    r (i + 1) = 9 ∧\\n      carry r (i + 1 + 1) = 0 ∧\\n      carry r (M - (i + 1)) = 1 ∧\\n      carry q (i + 1 + 1) = 1 ∧\\n      carry q (M - (i + 1)) = 1 := by\\n  have hprev := (folded_carry_transition r M i (by omega) hr.2.2.2.1).2\\n  have hrlow := (folded_carry_transition r M (i + 1) hi hr.2.2.2.1).1\\n  have hqt := folded_carry_transition q (M + 1) (i + 1)\\n    (by omega) hq.2.2.2.1\\n  have he := next_column_overflow_interior r M (i + 1)\\n    (by omega) hi hr.2.2.2.1 hcr\\n  have hbr := carry_bounded r M hr.2.2.1 (M - 1 - i) (by omega)\\n  have hbq := carry_bounded q (M + 1) hq.2.2.1\\n    (M - (i + 1)) (by omega)\\n  have hx := hr.2.2.1 (i + 1) hi\\n  rw [hv,hrh] at hprev\\n  rw [hrl] at hrlow\\n  rw [show M + 1 - (i + 1) = M - i by omega,\\n    show M + 1 - 1 - (i + 1) = M - (i + 1) by omega,\\n    hql,hqh] at hqt\\n  rw [show i + 1 - 1 = i by omega,\\n    show M - (i + 1) + 1 = M - i by omega,\\n    hv,hrl,hrh,hrow (i + 1) (by omega)] at he\\n  have hrin : carry r (M - (i + 1)) = 1 := by\\n    have hsame : M - (i + 1) = M - 1 - i := by omega\\n    rw [hsame]\\n    omega\\n  rw [hrin] at he\\n  have hqv : q (i + 1) = 9 := by omega\\n  have hrv : r (i + 1) = 9 := by omega\\n  have hrl' : carry r (i + 1 + 1) = 0 := by omega\\n  have hql' : carry q (i + 1 + 1) = 1 := by omega\\n  have hqh' : carry q (M - (i + 1)) = 1 := by omega\\n  exact ⟨hrv,hrl',hrin,hql',hqh'⟩\\n\\n/-- The same reflected carry sequence must reach its true terminal\\nboundary. A skew nine-port cannot be continued by a complete overflowing\\nsource whose next folded row has the indicated actual carries. -/\\n\",\n      \"complete_body_pin\": {\n        \"blob\": \"5a0471bbaa93dd6aee40af5adfe76db4449986d4\",\n        \"sha256\": \"0edd237b40e0526fb15b973c81bcae23576bbde5aa897a09461eedab26ec4e41\",\n        \"bytes\": 1921\n      }\n    },\n    {\n      \"name\": \"skew_nine_impossible\",\n      \"original\": {\n        \"start\": 2438,\n        \"end\": 3651\n      },\n      \"current\": {\n        \"start\": 2411,\n        \"end\": 3624\n      },\n      \"complete_body\": \"theorem skew_nine_impossible\\n    (r q : Nat → Nat) (M i : Nat)\\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\\n    (hcr : carry r M = 1)\\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\\n    (hi : i < M)\\n    (hv : r i = 9)\\n    (hrl : carry r (i + 1) = 0)\\n    (hrh : carry r (M - i) = 1)\\n    (hql : carry q (i + 1) = 1)\\n    (hqh : carry q (M - i) = 1) : False := by\\n  have hrun : ∀ n, i + n < M →\\n      r (i + n) = 9 ∧\\n        carry r (i + n + 1) = 0 ∧\\n        carry r (M - (i + n)) = 1 ∧\\n        carry q (i + n + 1) = 1 ∧\\n        carry q (M - (i + n)) = 1 := by\\n    intro n\\n    induction n with\\n    | zero =>\\n        intro _hn\\n        simpa only [Nat.add_zero] using\\n          (show r i = 9 ∧ carry r (i + 1) = 0 ∧\\n            carry r (M - i) = 1 ∧ carry q (i + 1) = 1 ∧\\n            carry q (M - i) = 1 from ⟨hv,hrl,hrh,hql,hqh⟩)\\n    | succ n ih =>\\n        intro hn\\n        obtain ⟨hv',hrl',hrh',hql',hqh'⟩ := ih (by omega)\\n        have hs := skew_step r q M (i + n) hr hq hcr hrow\\n          (by omega) hv' hrl' hrh' hql' hqh'\\n        simpa only [Nat.add_assoc] using hs\\n  have hlast := hrun (M - 1 - i) (by omega)\\n  have hindex : i + (M - 1 - i) + 1 = M := by omega\\n  rw [hindex,hcr] at hlast\\n  omega\\n\\n\",\n      \"complete_body_pin\": {\n        \"blob\": \"6a7a3af6e2dc50b0d237f162e3087cc5d9835a29\",\n        \"sha256\": \"906f69bdbe0ac4ae21a1f417fb4dbafa5ea08ac32679fc5db104372ec7d780cd\",\n        \"bytes\": 1247\n      }\n    }\n  ],\n  \"imports_unchanged\": true,\n  \"options_unchanged\": true,\n  \"printed_endpoint_unchanged\": true,\n  \"dependency_closure_unchanged\": true,\n  \"reason\": \"The sole compilation error is an unused open of SevenColumnProjection, which is absent from the module's exact foundation-only import closure. Delete only that open directive; the two proof bodies already elaborate in the original failed compile and remain byte-exact.\",\n  \"original_run\": 51953122505,\n  \"original_attempt\": 1,\n  \"original_group\": \"history\",\n  \"original_job\": 160629252850,\n  \"strict_compilation_pending\": true,\n  \"new_admissions\": 0\n}\n",
      "pin": {
        "blob": "7cdccd79e18914db75991533d744a360b483caad",
        "sha256": "8578f9155b1c136abed36b6170aed3594aeacb1acad4420be68ed1780eec3077",
        "bytes": 5533,
        "mode": 292
      },
      "readback": true,
      "object": {
        "schema": "p196-skew-nine-namespace-repair-delta-v1",
        "original_source": {
          "blob": "b2e29982b4547681dc9069fab389560acd40d5bb",
          "sha256": "313ff6bc40d6414f53974a29b363c639c5299d6b69fed3919a953bcdbfe3b661",
          "bytes": 3769
        },
        "current_source": {
          "blob": "9753be69b98ed2486b981e19b78b1975f3b016d6",
          "sha256": "cc3f3d315c972d763c1441e270dc65855bdf6e270d342a40808bc5d75661d355",
          "bytes": 3742
        },
        "original_compile_error": {
          "blob": "d5b53945fa067f64cb9ceb91ce92e7410e8a8358",
          "sha256": "31b0bf18ad8e999706ba8452331964a5b216b85129cdb8b87978b3ba1b1c7881",
          "bytes": 312
        },
        "operation": {
          "character_offset": 418,
          "before": "open SevenColumnProjection\n",
          "after": ""
        },
        "complete_forward_exact": true,
        "complete_reverse_exact": true,
        "all_two_proof_declarations_exact": [
          {
            "name": "skew_step",
            "original": {
              "start": 535,
              "end": 2438
            },
            "current": {
              "start": 508,
              "end": 2411
            },
            "complete_body": "private theorem skew_step\n    (r q : Nat → Nat) (M i : Nat)\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\n    (hcr : carry r M = 1)\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\n    (hi : i + 1 < M)\n    (hv : r i = 9)\n    (hrl : carry r (i + 1) = 0)\n    (hrh : carry r (M - i) = 1)\n    (hql : carry q (i + 1) = 1)\n    (hqh : carry q (M - i) = 1) :\n    r (i + 1) = 9 ∧\n      carry r (i + 1 + 1) = 0 ∧\n      carry r (M - (i + 1)) = 1 ∧\n      carry q (i + 1 + 1) = 1 ∧\n      carry q (M - (i + 1)) = 1 := by\n  have hprev := (folded_carry_transition r M i (by omega) hr.2.2.2.1).2\n  have hrlow := (folded_carry_transition r M (i + 1) hi hr.2.2.2.1).1\n  have hqt := folded_carry_transition q (M + 1) (i + 1)\n    (by omega) hq.2.2.2.1\n  have he := next_column_overflow_interior r M (i + 1)\n    (by omega) hi hr.2.2.2.1 hcr\n  have hbr := carry_bounded r M hr.2.2.1 (M - 1 - i) (by omega)\n  have hbq := carry_bounded q (M + 1) hq.2.2.1\n    (M - (i + 1)) (by omega)\n  have hx := hr.2.2.1 (i + 1) hi\n  rw [hv,hrh] at hprev\n  rw [hrl] at hrlow\n  rw [show M + 1 - (i + 1) = M - i by omega,\n    show M + 1 - 1 - (i + 1) = M - (i + 1) by omega,\n    hql,hqh] at hqt\n  rw [show i + 1 - 1 = i by omega,\n    show M - (i + 1) + 1 = M - i by omega,\n    hv,hrl,hrh,hrow (i + 1) (by omega)] at he\n  have hrin : carry r (M - (i + 1)) = 1 := by\n    have hsame : M - (i + 1) = M - 1 - i := by omega\n    rw [hsame]\n    omega\n  rw [hrin] at he\n  have hqv : q (i + 1) = 9 := by omega\n  have hrv : r (i + 1) = 9 := by omega\n  have hrl' : carry r (i + 1 + 1) = 0 := by omega\n  have hql' : carry q (i + 1 + 1) = 1 := by omega\n  have hqh' : carry q (M - (i + 1)) = 1 := by omega\n  exact ⟨hrv,hrl',hrin,hql',hqh'⟩\n\n/-- The same reflected carry sequence must reach its true terminal\nboundary. A skew nine-port cannot be continued by a complete overflowing\nsource whose next folded row has the indicated actual carries. -/\n",
            "complete_body_pin": {
              "blob": "5a0471bbaa93dd6aee40af5adfe76db4449986d4",
              "sha256": "0edd237b40e0526fb15b973c81bcae23576bbde5aa897a09461eedab26ec4e41",
              "bytes": 1921
            }
          },
          {
            "name": "skew_nine_impossible",
            "original": {
              "start": 2438,
              "end": 3651
            },
            "current": {
              "start": 2411,
              "end": 3624
            },
            "complete_body": "theorem skew_nine_impossible\n    (r q : Nat → Nat) (M i : Nat)\n    (hr : Admissible M r) (hq : Admissible (M + 1) q)\n    (hcr : carry r M = 1)\n    (hrow : ∀ j, j < M + 1 → nextColumns r M j = q j)\n    (hi : i < M)\n    (hv : r i = 9)\n    (hrl : carry r (i + 1) = 0)\n    (hrh : carry r (M - i) = 1)\n    (hql : carry q (i + 1) = 1)\n    (hqh : carry q (M - i) = 1) : False := by\n  have hrun : ∀ n, i + n < M →\n      r (i + n) = 9 ∧\n        carry r (i + n + 1) = 0 ∧\n        carry r (M - (i + n)) = 1 ∧\n        carry q (i + n + 1) = 1 ∧\n        carry q (M - (i + n)) = 1 := by\n    intro n\n    induction n with\n    | zero =>\n        intro _hn\n        simpa only [Nat.add_zero] using\n          (show r i = 9 ∧ carry r (i + 1) = 0 ∧\n            carry r (M - i) = 1 ∧ carry q (i + 1) = 1 ∧\n            carry q (M - i) = 1 from ⟨hv,hrl,hrh,hql,hqh⟩)\n    | succ n ih =>\n        intro hn\n        obtain ⟨hv',hrl',hrh',hql',hqh'⟩ := ih (by omega)\n        have hs := skew_step r q M (i + n) hr hq hcr hrow\n          (by omega) hv' hrl' hrh' hql' hqh'\n        simpa only [Nat.add_assoc] using hs\n  have hlast := hrun (M - 1 - i) (by omega)\n  have hindex : i + (M - 1 - i) + 1 = M := by omega\n  rw [hindex,hcr] at hlast\n  omega\n\n",
            "complete_body_pin": {
              "blob": "6a7a3af6e2dc50b0d237f162e3087cc5d9835a29",
              "sha256": "906f69bdbe0ac4ae21a1f417fb4dbafa5ea08ac32679fc5db104372ec7d780cd",
              "bytes": 1247
            }
          }
        ],
        "imports_unchanged": true,
        "options_unchanged": true,
        "printed_endpoint_unchanged": true,
        "dependency_closure_unchanged": true,
        "reason": "The sole compilation error is an unused open of SevenColumnProjection, which is absent from the module's exact foundation-only import closure. Delete only that open directive; the two proof bodies already elaborate in the original failed compile and remain byte-exact.",
        "original_run": 51953122505,
        "original_attempt": 1,
        "original_group": "history",
        "original_job": 160629252850,
        "strict_compilation_pending": true,
        "new_admissions": 0
      }
    },
    "log": {
      "raw": "/home/runner/work/_temp/p196-hosted-actual196-a0-history04/outputs/hosted_actual196_a0_history04_history_attempt01/payload/sources/P196/Actual196OverflowSkewNine.lean:14:5: error: unknown namespace 'SevenColumnProjection'\n'Actual196OverflowSkewNine.skew_nine_impossible' depends on axioms: [propext, Quot.sound]\n",
      "pin": {
        "blob": "d5b53945fa067f64cb9ceb91ce92e7410e8a8358",
        "sha256": "31b0bf18ad8e999706ba8452331964a5b216b85129cdb8b87978b3ba1b1c7881",
        "bytes": 312,
        "mode": 292
      },
      "readback": true
    }
  },
  "foundation_locator": {
    "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "bytes": 218799,
    "mode": 292
  },
  "expected": 43,
  "execution": "Pure source/data checks; no Lean/native/AST invocation."
}
