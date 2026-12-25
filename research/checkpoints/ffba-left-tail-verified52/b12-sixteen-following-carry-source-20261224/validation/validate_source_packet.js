// Data-only validator. No filesystem, network, Lean, Python, object loading, or arithmetic search.
function validatePacket(packet, H) {
  const checks = [];
  const check = (name, pass) => {
    checks.push({name, pass: Boolean(pass)});
    if (!pass) throw new Error(name);
  };
  const path = "RootEightThirteenTwelveSixteenFollowingCarry.lean";
  const source = packet[path];
  const intf = JSON.parse(packet["interface.json"]);
  const deps = JSON.parse(packet["dependency_bindings.json"]);
  const reg = JSON.parse(packet["registry.json"]);
  const own = H.inspectLeanSource(source);
  const parent = packet["support/RootEightThirteenTwelveSixteenNineExclusion.lean"];
  const pi = H.inspectLeanSource(parent);
  const compact = source.replace(/\s/g, "");
  check("source-sha256", H.sha256(source) === "d55f40080b341b734c260536713ade2991f91b70aa2b9e86ae45809ec4b7c02f");
  check("source-utf8-bytes", H.utf8(source).length === 29203);
  check("one-current-parent-import", JSON.stringify(own.imports) === JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion"]));
  check("exact-two-audits", JSON.stringify(own.audits) === JSON.stringify(reg.audits) && own.audits.length === 2);
  check("exact-thirteen-declarations", Object.keys(own.declarations).length === 13);
  check("interface-imports-audits", JSON.stringify(intf.imports) === JSON.stringify(own.imports) && JSON.stringify(intf.audits) === JSON.stringify(own.audits));
  for (const [name, header] of Object.entries(intf.all_headers))
    check("exact-current-header:" + name, own.declarations[name]?.header === header);
  check("registry-current-source", reg.source_sha256 === H.sha256(source) && reg.source_utf8_bytes === H.utf8(source).length && reg.source_path === path);
  check("registry-pending", reg.status === "SOURCE_ONLY_ALL_NATIVE_GATES_PENDING" && reg.endpoint_count === 2);
  const oldName = "returning_phase10_twelve_one_sixteen_second_ne_nine";
  const newName = "returning_phase10_twelve_one_sixteen_following_carry";
  const oldHeader = pi.declarations["UniformCapLeftTailDynamics." + oldName].header;
  check("exact-parent-header", intf.parent_header === oldHeader);
  const prefix = oldHeader.replace(oldName, newName).slice(0, -2).trimEnd();
  check("literal-parent-header-prefix", intf.current_header.startsWith(prefix + " ∧"));
  check("one-new-conditional-field", intf.current_header.slice(prefix.length) ===
    " ∧\n          (F.headD 0=16 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →\n            exitCarry D.tail.tail.reverse 1=0) :=");
  check("seventy-two-to-seventy-three", intf.parent_fields === 72 && intf.current_fields === 73 && intf.parent_witness_names.length === 72 && intf.current_witness_names.length === 73);
  check("same-ordered-old-witnesses", JSON.stringify(intf.current_witness_names.slice(0, 72)) === JSON.stringify(intf.parent_witness_names) && intf.current_witness_names[72] === "hfollowing");
  check("same-ordered-return-constructor", compact.includes("exact⟨" + intf.current_witness_names.join(",") + "⟩"));
  check("same-ordered-corollary-destructure", compact.includes("obtain⟨" + intf.current_witness_names.join(",") + "⟩:="));
  check("parent-source-pin", H.sha256(parent) === "50a1aff38b9129871269f803c4b2ae9adfb2ed1c611291084807626ce7979ff2");
  check("eight-private-parent-apis", deps.private_parent_api_bindings.length === 8 && (source.match(/Lean\.mkPrivateNameCore/g) || []).length === 8);
  for (const a of deps.private_parent_api_bindings) {
    check("private-header:" + a.name, pi.declarations[a.name]?.header === a.header);
    check("private-source-pin:" + a.name, a.source_sha256 === H.sha256(parent) && a.source_git_blob === "39bf036834d51d624e4f6c9c73970ab83ef21a8b");
    check("private-explicit-term-name:" + a.name, source.includes(String.fromCharCode(96) + a.name + "))"));
  }
  const fragments = {
    "new-phase14-j-domain": "(hjlo : 10≤j) (hjhi : j≤15)",
    "new-source-f-domain": "(hVword : V=2::4::5::f::H) (hf : f=5 ∨ f=6)",
    "full-phase14-terminal": "(hmap : phase14Prefix U=(11::B)++[16])",
    "short-B-boundary": "have hBlen : 3≤B.length := by omega",
    "B-third-upper": "have hb2 : b2≤7 := by omega",
    "B-true-inlet-one": "have htail : exitCarry B3.reverse 1≤1",
    "same-B-zero-versus-one": "(hzero.2.symm.trans hone)",
    "full-A-terminal": "A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1",
    "actual-following-reverse-carry": "(hrr : exitCarry D.tail.tail.reverse 1=1)",
    "complete-residual-terminal-z": "(hTword : T=residualImage (2::a::A2) 8 z)",
    "residual-true-high-inlet": "exitCarry A2.reverse ((z+1)/10)≤1",
    "actual-low-inlet-after-six": "let K := N152CarrySeparation.NeutralRunInverse.aligned P 0 1",
    "phase12-second-aligned": "have hw : w=13 ∨ w=14",
    "phase12-actual-following-quotient": "have hwr : exitCarry (w::K).reverse 0=1",
    "phase12-fourth-five-six": "have hvalue : V.tail.tail.tail.headD 0=(w-10)+2",
    "dependent-cons-reflexive-witness": "exact ⟨f,H,rfl,hf⟩",
    "same-trace-B-source-state": "ffba_sixteen_following_source_nine_carry_one _ _ _ _ _ _ hlater.2.2.2.1 hB9",
    "D-eleven-exact-call": "following_one_aligned_source D A z 11 4 hz (Or.inl rfl) (by decide)",
    "D-thirteen-exact-call": "following_one_aligned_source D A z 13 8 hz (Or.inr rfl) (by decide)",
    "T-second-ten-contradiction": "have hT10 : T.tail.headD 0=10",
    "same-physical-Q-following": "exitCarry (Q 9).tail.tail.tail.tail.reverse 1=0",
    "same-physical-Q-F-tail": "simpa only [h7word,hUword,List.tail_cons] using h16",
    "same-physical-Q-D-tail": "simpa only [hDid] using hfollowing hf16 hDcase",
    "accounting-namespace": "open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge",
    "fixed-heartbeats": "set_option maxHeartbeats 4000000",
    "fixed-depth": "set_option maxRecDepth 10000",
    "no-implicit-parameters": "set_option autoImplicit false",
    "no-async-elaboration": "set_option Elab.async false"
  };
  for (const [name, fragment] of Object.entries(fragments))
    check(name, source.includes(fragment));
  check("no-unsupported-proof-placeholders", !/\b(?:sorry|admit|native_decide|run_tac|evalTactic|by_contra)\b/.test(source));
  check("no-reduce-procedure-as-rewrite-rule", !/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/.test(source));
  check("no-Nat-reduceEq", !source.includes("Nat.reduceEq"));
  check("direct-import-binding", deps.direct_imports.length === 1 && deps.direct_imports[0].module === own.imports[0] && deps.direct_imports[0].sha256 === H.sha256(parent));
  for (const row of deps.source_snapshots)
    check("source-snapshot:" + row.path, typeof packet[row.path] === "string" && H.sha256(packet[row.path]) === row.sha256 && H.utf8(packet[row.path]).length === row.utf8_bytes);
  const coreText = packet[deps.accepted_api_boundary.core_path];
  const core = JSON.parse(coreText);
  check("accepted501-exact-prefix", H.sha256(coreText) === deps.accepted_api_boundary.sha256 && core.pairs.length === 501);
  check("fifteen-reused-api-tuples", deps.exact_accepted_api_tuples.length === 15);
  for (const row of deps.exact_accepted_api_tuples) {
    const found = core.pairs.find(x => x.module === row.module);
    check("accepted-tuple:" + row.module, found && found.source_sha256 === row.source_sha256 && found.object_sha256 === row.object_sha256 && JSON.stringify(found.imports) === JSON.stringify(row.imports));
  }
  for (const row of deps.adopted_reviews)
    check("adopted-full-review:" + row.path, H.sha256(packet[row.path]) === row.sha256 && H.utf8(packet[row.path]).length === row.utf8_bytes);
  const review = JSON.parse(packet["adopted_reviews/sixteen_second_nine_tail_review.json"]);
  check("current-parent-peer-PASS", review.status === "PASS_STATIC_SOURCE_MATHEMATICS_AND_API" && review.source_sha256 === H.sha256(parent));
  const pm = JSON.parse(packet["adopted_parent/manifest.json"]);
  const pb = JSON.parse(packet["adopted_parent/publication_binding.json"]);
  check("parent-manifest-retained", JSON.stringify(pm).includes(H.sha256(parent)));
  check("parent-actual-publication-retained", JSON.stringify(pb).includes("fdfd33ecdc725aa82ef57df88e2e55671dd96392"));
  check("source-outside38", deps.scope.outside_frozen_cohort === 38);
  check("zero-execution-declaration", Object.values(deps.execution).every(x => x === 0));
  return {status:"PASS_CLOUD_SOURCE_DATA_AND_INTERFACE_ONLY", checks, check_count:checks.length};
}
