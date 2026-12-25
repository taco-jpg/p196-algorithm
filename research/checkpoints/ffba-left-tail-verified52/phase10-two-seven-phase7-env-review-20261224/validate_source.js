function validateB10Phase7(context, sha256, utf8) {
  const checks = [];
  const check = (name, pass, details = null) => {
    checks.push({name, passed: Boolean(pass), details});
  };
  const imports = text => [...text.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x => x[1]);
  const source = context.source.text;
  const norm = text => text.replace(/\s+/g, " ").trim();
  check("candidate exact SHA256", sha256(source) === context.source.sha256);
  check("candidate exact UTF8 bytes", utf8(source).length === context.source.bytes);
  check("candidate imports ordered", JSON.stringify(imports(source)) === JSON.stringify(context.source.imports));
  check("two public theorem headers", context.source.headers.length === 2);
  const audits = [...source.matchAll(/^#print axioms (.+)$/gm)].map(x => "UniformCapLeftTailDynamics." + x[1]);
  check("two exact endpoint audit declarations", JSON.stringify(audits) === JSON.stringify(context.source.declaredEndpoints));
  check("no placeholder, native_decide or evaluation commands",
    !/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|#eval|#reduce)\b/m.test(source));
  check("no known unavailable tactics", !/\b(?:conv_lhs|by_contra|norm_num)\b/.test(source));
  check("explicit namespaces resolve carries and returning predicate",
    source.includes("open N152CarrySeparation N152CarrySeparation.NeutralRunInverse") &&
    source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  for (const option of ["set_option autoImplicit false", "set_option Elab.async false",
      "set_option maxRecDepth 10000", "set_option maxHeartbeats 4000000"])
    check(option, source.includes(option));
  for (const binding of context.bindings) {
    const text = context.texts.find(row => row.module === binding.module).text;
    check(binding.module + " exact source", sha256(text) === binding.source_sha256);
    check(binding.module + " exact length", utf8(text).length === binding.source_utf8_bytes);
    check(binding.module + " exact imports", JSON.stringify(imports(text)) === JSON.stringify(binding.imports));
  }
  check("accepted inverse source exact core hash", sha256(context.neutral.text) === context.neutral.source_sha256);
  check("accepted inverse ordered imports", JSON.stringify(imports(context.neutral.text)) === JSON.stringify(context.neutral.imports));
  const inverseHeader = "theorem nonnine_cell_unique (x y l h j : Nat) (hx : x≤18) (hy : y≤18) (hl : l≤1) (hh : h≤1) (hj : j≤1) (hout : (x+h)/10 = (y+j)/10) (hd : (x+l)%10+(x+h)%10 = (y+l)%10+(y+j)%10) (hn : (x+l)%10+(x+h)%10 ≠ 9) : x=y ∧ h=j";
  check("accepted inverse complete argument and conclusion order", norm(context.neutral.text).includes(norm(inverseHeader)));
  const alignedHeader = "theorem aligned_cons (a : Nat) (A : List Nat) (l h : Nat) : aligned (a::A) l h = ((a+l)%10 + (a+exitCarry A.reverse h)%10) :: aligned A ((a+l)/10) h";
  check("accepted aligned_cons actual inlets", norm(context.neutral.text).includes(norm(alignedHeader)));
  for (const prior of context.adopted_reviews) {
    const report = JSON.parse(prior.text);
    check(prior.row.key + " adopted review hash", sha256(prior.text) === prior.row.sha256);
    check(prior.row.key + " adopted review length", utf8(prior.text).length === prior.row.utf8_bytes);
    check(prior.row.key + " static review status", report.status === "PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
  }
  check("ten references to accepted inverse only", (source.match(/:= nonnine_cell_unique /g) || []).length === 10);
  check("all ten explicit reference cells retained",
    ["r 11 0 c 1", "r 16 0 c 0", "s 0 1 d 0", "s 4 1 d 1", "s 2 1 d 1",
     "s 7 1 d 0", "s 10 1 d 0", "s 14 1 d 1", "s 12 1 d 1", "s 17 1 d 0"]
     .every(args => source.includes("nonnine_cell_unique " + args)));
  check("actual first reverse carry retained", source.includes("let c := exitCarry C.reverse 0"));
  check("actual second reverse carry retained", source.includes("let d := exitCarry F.reverse 0"));
  check("actual nested quotient retained", source.includes("have hscarry : (s+d)/10=c"));
  check("actual second forward quotient retained", source.includes("have hq : (s+1)/10=c"));
  check("empty U uses actual reverse exit", source.includes("| nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at hUr"));
  check("singleton U uses full residual length", source.includes("congrArg List.length hCmap") &&
    source.includes("hEne (List.length_eq_zero_iff.mp hlen)"));
  check("raw F may remain empty", !context.source.headers[0].header.includes("F≠[]"));
  check("physical F is now nonempty", context.source.headers[1].header.includes("bounded F ∧ F≠[]"));
  check("both raw actual exterior ports retained", context.source.headers[0].header.includes("(hUr : exitCarry U.reverse 0=1)") &&
    context.source.headers[0].header.includes("(hUf : exitCarry U 0=0)"));
  check("complete residual terminal8 retained in both endpoints",
    context.source.headers.every(h => norm(h.header).includes("(exitCarry (s::F).reverse 0) 0++[8]")));
  check("physical wrapper keeps same original trace", context.source.headers[1].header.includes("PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧"));
  check("same Q physical dependency applications",
    source.includes("returning_phase10_two_seven_phase8_source Q h R A T z hrow10 htrace") &&
    source.includes("returning_phase7_eight_complete_cut Q h"));
  check("full map joined at same Q8", source.includes("h8image.symm.trans h8word"));
  check("same original witnesses returned", source.includes("exact ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,"));
  check("successor exact three-edit forward reconstruction", context.successor_delta.exact_forward_reconstruction);
  check("successor exact three-edit inverse reconstruction", context.successor_delta.exact_reverse_reconstruction);
  check("raw complete theorem unchanged", context.successor_delta.raw_prefix_byte_identical);
  check("physical F nil gives full E singleton", source.includes("have hE8 : E=[8] := by"));
  check("physical F nil keeps both D cases", source.includes("have hDcase : D=[9] ∨ D=[14] := by"));
  check("full phase8 residual used in nil proof", source.includes("have he := hresidual") && source.includes("rw [hE8] at he"));
  check("only full terminal16 cancelled", (source.match(/List\.append_cancel_right he'/g) || []).length === 4);
  check("actual reverse inlet1 exit0 rejects both singleton D cases", source.includes("rcases hDcase with rfl|rfl <;> simp [exitCarry] at hDr"));
  check("physical constructor inserts hFne once", source.includes("h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage⟩"));
  return {schema:"p196-b10-phase7-source-data-validation/v1",
    execution:"FUNCTIONS_V8_TEXT_HASH_METADATA_ONLY",
    pass:checks.every(x => x.passed),check_count:checks.length,checks,
    mathematical_enumeration:false,native_calls:0,compiler_calls:0,checker_calls:0,
    adapter_imports:0,prepare_calls:0,read_intake_calls:0,proof_replays:0,
    artifact_downloads:0,object_reads:0,ref_updates:0};
}
