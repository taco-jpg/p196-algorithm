function phase38DataChecks(c, sha256, utf8) {
 const checks=[];const test=(name,passed)=>checks.push({name,passed:!!passed});
 const imp=s=>[...s.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x=>x[1]);
 const norm=s=>s.replace(/\s+/g," ").trim();
 for(const x of c.sources){test(x.module+" SHA",sha256(x.text)===x.sha256);test(x.module+" bytes",utf8(x.text).length===x.bytes);test(x.module+" imports",JSON.stringify(imp(x.text))===JSON.stringify(x.imports));test(x.module+" endpoints",JSON.stringify([...x.text.matchAll(/^#print axioms (.+)$/gm)].map(a=>a[1]))===JSON.stringify(x.endpoints));test(x.module+" no unsupported or placeholder proof",!/\b(?:sorry|admit|native_decide|by_contra|conv_lhs)\b|^\s*(?:axiom|unsafe|#eval|#reduce)\b/m.test(x.text));}
 for(const x of [...c.accepted,...c.pending]){test(x.module+" exact source tuple",sha256(x.text)===x.source_sha256);test(x.module+" ordered source imports",JSON.stringify(imp(x.text))===JSON.stringify(x.imports));}
 test("all76 canonical frame literals",c.frames.literal_row_count===76);test("leftFrame38 equals8 after actual overrides",c.frames.phase38_equals_phase8);test("leftFrame39 equals33 after actual overrides",c.frames.phase39_equals_phase33);
 const s=c.sources[0].text,p=c.sources[1].text;
 test("complete phase38 terminal16",s.includes("phase8Prefix A 8=Z++[16]"));
 test("complete phase39 genuine ports",norm(s).includes("exitCarry A 0=1 ∧ exitCarry A.reverse 1=1"));
 test("factor includes empty R",norm(s).includes("theorem phase38_terminal_eight_factor (R : List Nat) (hR : bounded R) :"));
 test("same R inlet1 in factor",s.includes("have hc : exitCarry R 1≤1"));
 test("terminal8 appended to both operands",s.includes("(l₁' := [8]) (l₂' := [8]) hlen"));
 test("T nil contradiction uses full pair",s.includes("digits,exitCarry,PhaseThirtyThreeTerminalPair] at hh"));
 test("actual T forward0 retained",s.includes("(hcT : exitCarry T 0=0)"));
 test("actual R previous inlet1 retained",s.includes("phase38_seam_four (R.getLastD 0) (exitCarry R.dropLast 1)")&&s.includes("phase38_seam_eight (R.getLastD 0) (exitCarry R.dropLast 1)"));
 test("actual T previous inlet0 retained",s.includes("have hTb := exit_bound T.dropLast 0"));
 test("four exact terminal rows",norm(s).includes("(t=2 ∧ p=0 ∧ a=12 ∧ b=0) ∨ (t=6 ∧ p=1 ∧ a=12 ∧ b=0) ∨ (t=4 ∧ p=0 ∧ a=16 ∧ b=1) ∨ (t=8 ∧ p=1 ∧ a=16 ∧ b=1)"));
 test("existing D39 literal lookup",JSON.stringify(c.domains.rows.find(x=>x.phase===39).admissible)==="[12,16]");
 test("existing D40 literal lookup",JSON.stringify(c.domains.rows.find(x=>x.phase===40).admissible)==="[5,14]");
 test("same actual two phase edges",p.includes("have he38 := h 38 (by decide)")&&p.includes("have he39 := h 39 (by decide)"));
 test("same T/R whole-row equality",p.includes("have hrow39 : Q 39=L")&&p.includes("rw [phase38_terminal_eight_factor R hR] at hmap38"));
 test("only common terminal16 cancelled",p.includes("exact (List.append_cancel_right hmap38).symm"));
 test("existing physical terminal API reused",p.includes("phase33_aligned_terminal_pair L hL hLne ha hz"));
 test("same T raw pullback",p.includes("phase38_zero_aligned_terminal_pullback T hT hR hT0 hp"));
 test("Q37 actual preceding carry retained",p.includes("exitCarry (Q 37).dropLast 0=exitCarry T.dropLast 0"));
 test("same head10 antecedent",p.includes("returning_phase29_ten_phase35_terminal Q h hhead29"));
 test("prior nine components kept",p.includes("exact ⟨h27,h31,hheads,hinterior,hpair33,hpenultimate,hpair35,h16,h15,"));
 test("two explicit nil simplifications",p.split("List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false").length-1===2);
 test("preventive delta reverses exactly",c.delta.exact_reverse_reconstruction);
 test("length_eq_zero available in pinned Lean",c.lean_length_alias_present);
 return{schema:"p196-phase38-forty-independent-source-data-checks/v1",execution:"FUNCTIONS_V8_TEXT_HASH_EXISTING_LITERAL_DATA_ONLY",pass:checks.every(x=>x.passed),check_count:checks.length,checks,numeric_census:false,native_calls:0,compiler_calls:0,checker_calls:0,intake_calls:0,proof_replays:0,object_reads:0,artifact_downloads:0,ref_updates:0};
}
