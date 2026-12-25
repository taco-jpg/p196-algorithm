/* Independent static source/API checks only. No Lean, native replay, enumeration, or artifact access. Inputs are exact immutable text bodies identified in PROOF_API_BINDINGS.json. U supplies UTF-8 and SHA256; G supplies Git blob SHA1. */

function extraBase(I,U,G){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b)}};
 const s=I.source.content,a=I.audit.content,o=I.originalSource.content,p=I.patch,module="P196.Actual196NongrowthAdjacency.OuterSevenFourNineExtraPredecessorFilter";
 for(const [name,r] of [["original source",I.originalSource],["corrected source",I.source],["audit",I.audit]])add(name+" exact pin",same(P(r.content),r.pin));
 add("one unique comment forward",o.split(p.before).length===2&&o.replace(p.before,p.after)===s);
 add("one unique comment inverse",s.split(p.after).length===2&&s.replace(p.after,p.before)===o);
 add("one UTF8 byte removed",P(o).bytes-P(s).bytes===1);add("audit unchanged",a===I.originalAudit.content);
 add("original adjacent doc comments observed",o.includes(p.before+"/-- The extra ancestor time is derived; t=3 is not silently included. -/"));
 add("corrected ordinary comment followed by one doc token",s.includes(p.after+"/-- The extra ancestor time is derived; t=3 is not silently included. -/"));
 add("Lean419 single optional doc modifier",I.command.includes("optional docComment >>")&&I.command.includes("declModifiers false >>"));
 add("Lean419 one comment block",I.term.includes("rawFn (finishCommentBlock (pushMissingOnError := true) 1)")&&I.term.includes('ppDedent $ "/--" >> ppSpace >> commentBody >> ppLine'));
 add("Nat zero projection APIs",I.natBasic.includes("protected theorem eq_zero_of_add_eq_zero_left (h : n + m = 0) : m = 0 :=")&&I.natLemmas.includes("protected theorem eq_zero_of_add_eq_zero_right (h : n + m = 0) : n = 0 :="));
 add("Nat.add_pos_left argument order",I.natLemmas.includes("protected theorem add_pos_left (h : 0 < m) (n) : 0 < m + n :="));
 add("Nat.mod_add_div exact identity",I.natDiv.includes("theorem mod_add_div (m k : Nat) : m % k + k * (m / k) = m :="));
 add("Nat.sub_sub exact identity",I.natBasic.includes("protected theorem sub_sub (n m k : Nat) : n - m - k = n - (m + k)"));
 add("namespace",s.includes("namespace "+module+"\n")&&s.includes("\nend "+module+"\n"));
 add("single direct import",same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds"]));
 add("audit sole new module import",same([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
 const names=["four_step_head749_extra_predecessor_filter","actual196_head749_extra_predecessor_filter"],endpoints=names.map(n=>module+"."+n),pm=[...s.matchAll(/^theorem (\w+)\b/gm)],am=[...a.matchAll(/^example\b/gm)];
 add("two exact public names",same(pm.map(m=>m[1]),names));add("two full audit examples",am.length===2);
 for(const [label,text] of [["source",s],["audit",a]])add(label+" exact axiom queries",same([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
 add("no proof escape or native tactic",!/\b(?:sorry|admit|native_decide|unsafe|run_tac)\b|^\s*axiom\s+/m.test(s+"\n"+a));
 add("no table premise",!s.includes("List (Nat × Nat × Nat × Nat)")&&!s.includes("candidate111")&&!s.includes("candidate34"));
 const opts=t=>[...t.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 add("four standard options",same(opts(s),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 add("audit options match",same(opts(s),opts(a)));
 const full={},expanded={},framing={},args={};
 pm.forEach((m,i)=>{const raw=s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)),at=am[i],ar=a.slice(at.index+at[0].length,a.indexOf(":=",at.index+at[0].length));full[endpoints[i]]=raw.trim();expanded[endpoints[i]]=ar.trim();framing[endpoints[i]]={raw_type:P(raw),indented_type:P(raw.slice(1,-1)),trimmed_type:P(raw.trim()),full_indented_type:raw.slice(1,-1)};
 add(names[i]+" raw source/audit equality",raw===ar);add(names[i]+" exact author type",raw.slice(1,-1)===I.authorApi.full_public_types[names[i]]);add(names[i]+" declared bytes",P(raw.slice(1,-1)).bytes===[368,344][i]);
 const begin=a.indexOf(endpoints[i],at.index),rest=a.slice(begin+endpoints[i].length),stop=rest.indexOf("\n\n");args[endpoints[i]]=rest.slice(0,stop<0?rest.length:stop).trim().split(/\s+/);
 add(names[i]+" full argument order",same(args[endpoints[i]],i===0?["p","L","ha","h0","h1","h2"]:["t","q","W","ht","hq","h0","h1","h2"]));});
 add("all public types match audits",same(full,expanded));
 const privateNames=[...s.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);add("22 private declarations retained",privateNames.length===22&&same(privateNames,[...o.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1])));
 const physicalInput=full[endpoints[0]].split(" :\n")[0],oldPhysicalInput=I.priorPhysicalType.trim().split(" :\n")[0];
 add("same six caller premises with one extra transition",physicalInput.replace(/\bp\b/g,"s").replaceAll("iterPairs s L 4","iterPairs s L 3")===oldPhysicalInput);
 add("actual t>=3 retained, no width/clock/terminal premise",full[endpoints[1]].includes("(ht : 3 ≤ t)")&&!/\((?:ht4|hW|hfirst|hterminal|hclock)\b/.test(full[endpoints[1]]));
 for(const key of ["foundation","prefix","head749","head312","incoming","head74"]){const r=I.providers[key];add("cached provider identity "+key,same(P(r.content),r.pin));}
 return {checks,full_public_types:full,full_expanded_types:expanded,type_framing:framing,audit_arguments:args,private_declaration_names:privateNames,source:P(s),audit:P(a),original_source:P(o)};
}

function extraWiring(I,D,U,G){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const s=I.source.content,between=(start,end)=>s.slice(s.indexOf(start),end?s.indexOf(end,s.indexOf(start)+start.length):undefined);
 const physical2=between("private theorem four_step_head749_fourth_two_fifth_nine","private theorem four_step_head749_fourth_four_fifth_support");
 const physical4=between("private theorem four_step_head749_fourth_four_fifth_support","theorem four_step_head749_extra_predecessor_filter");
 const incoming=between("private theorem predecessor_head690_fourth_positive","private theorem four_step_head749_fourth_two_fifth_nine");
 const time=between("private theorem actual_head749_room","theorem actual196_head749_extra_predecessor_filter");
 const actual=between("theorem actual196_head749_extra_predecessor_filter","\n#print axioms");
 const all=(text,x)=>x.every(t=>text.includes(t));
 const shared=[
 "let S : Nat × (Nat → Nat) := (nextWidth p L, nextColumns p L)",
 "let V := iterPairs S.2 S.1 1","let R := iterPairs S.2 S.1 2","let Q := iterPairs S.2 S.1 3",
 "have hQeq : Q = iterPairs p L 4 := iterPairs_from_successor p L 3",
 "three_step_head749_predecessor_thirds S.2 S.1 haS hQ0 hQ1 hQ2",
 "two_step_head312_clock_matrix S.2 S.1 haS hR0 hR1",
 "head117_fourth_incoming_boundary R.2 R.1 haR hnextW"];
 add("both physical branches retain exact P S V R Q identities",all(physical2,shared)&&all(physical4,shared));
 const correlated=["R.2 2 = 9 ∧ carry R.2 (R.1 - 3) = 0","S.2 2 = 0 ∧ V.2 2 = 0","carry S.2 (S.1 - 3) = 0","carry V.2 (V.1 - 2) = 0","S.2 2 = 4 ∧ V.2 2 = 9","carry S.2 (S.1 - 3) = 1","carry V.2 (V.1 - 2) = 1","carry V.2 (V.1 - 3) = 1"];
 add("both exact correlated third profiles retained",all(physical2,correlated)&&all(physical4,correlated));
 const widths=["have hQ7 : 7 ≤ Q.1 := head749_small_fourth_width","have hR7 : 7 ≤ R.1 := hQW ▸ hQ7","have hS6 : 6 ≤ S.1 := Nat.le_of_succ_le_succ hS7","have hV6 : 6 ≤ V.1 := hVS.symm ▸ hS6"];
 add("branch widths derived from actual profile",all(physical2,widths)&&all(physical4,widths));
 const small=between("private theorem head749_small_fourth_width","private theorem predecessor_head690_fourth_positive");
 add("width five center parity",all(small,["ha.2.2.2.2 2","change (1 : Nat) = 0 at hc"]));
 add("width six actual symmetry",all(small,["ha.2.2.2.1 2","change q 2 = q 3 at hs","exact (Nat.lt_irrefl 9) h3"]));
 add("extra incoming edge split on same P total carry",all(incoming,["by_cases hc0 : carry p L = 0","have hc1 : carry p L = 1","have hw : nextWidth p L = L","have hw : nextWidth p L = L + 1"]));
 add("nongrowth 6 9 0 inverse actual arguments",all(incoming,["nongrowing_six_inverse (p 0) (carry p (L - 1)) hb1 hcut0.symm he0","nongrowing_nine_inverse (p 1) (carry p (L - 2)) hb2 hcut1.symm he1","zero_after_high_one (p 2) (carry p (L - 3))","low_one_positive (p 3) (carry p (L - 4)) hcut3.symm"]));
 add("growing P delayed residue contradiction is same cut",all(incoming,["growing_six_inverse (p 0) (carry p (L - 1))","growing_six_nine_residue (p 1) (carry p (L - 2))","(p 1 + carry p (L - 2)) % 10 = 0","Nat.eq_zero_of_add_eq_zero_left he2.symm"]));
 const rshared=["carry R.2 3 = 1","(folded_carry_transition R.2 R.1 3 hRi3 haR.2.2.2.1).2","(R.2 3 + carry R.2 (R.1 - 4)) % 10","carry_bounded R.2 R.1 haR.2.2.1 (R.1 - 4)","carry_bounded R.2 R.1 haR.2.2.1 (R.1 - 5)"];
 add("both branches retain same R low and high cuts",all(physical2,rshared)&&all(physical4,rshared));
 add("fourth two exact inverse arguments",all(physical2,["nongrowing_two_inverse (R.2 3) (carry R.2 (R.1 - 4))","hRcut4bound hRhigh3.symm (hQ3.symm.trans hRnongrow3)"]));
 add("fourth four exact inverse arguments",all(physical4,["nongrowing_four_inverse (R.2 3) (carry R.2 (R.1 - 4))","hRcut4bound hRhigh3.symm (hQ3.symm.trans hRnongrow3)"]));
 const pos=["predecessor_head690_fourth_positive p L ha","(Nat.le_trans (by decide : 4 ≤ 6) hS6) hS0 hS1 hs2","folded_emission_no_overflow S.2 S.1 3 hSi3 haS.2.2.2.1 hcS"];
 add("both zero-profile exclusions use the actual extra P edge",all(physical2,pos)&&all(physical4,pos));
 add("p2 zero profile contradiction",all(physical2,["low_zero_positive (S.2 3) (carry S.2 (S.1 - 4))","zero_growing_from_zero (V.2 3) (carry V.2 (V.1 - 4)) hg","rw [hx0] at hV3positive"]));
 add("p2 nine profile exact shared V4 cut",all(physical2,["zero_growing_from_nine (V.2 3) (carry V.2 (V.1 - 4))","(hVhigh3.symm.trans hVcut3one) hg","rw [hv2, hx9, hVcut4one] at hg4","change R.2 4 = (V.2 4 + 1) % 10 at hg4"]));
 add("p2 same R fifth terminal computation",all(physical2,["high_one_bounded_nine (R.2 4) (carry R.2 (R.1 - 5))","(hRhigh4.symm.trans hRcut4one)","rw [hR3zero, hR4nine, hRcut5one] at he","change Q.2 4 = 9 at he"]));
 add("p4 zero profile eliminates V3 one",all(physical4,["low_zero_ge_two (S.2 3) (carry S.2 (S.1 - 4))","one_growing_from_zero (V.2 3) (carry V.2 (V.1 - 4))","exact False.elim ((by decide : ¬ (2 ≤ 1)) hV3lower)"]));
 add("p4 nine profile forces V3 ten",all(physical4,["have hV3ten : V.2 3 = 10","one_growing_from_nine (V.2 3) (carry V.2 (V.1 - 4))","(hVhigh3.symm.trans hVcut3one) hg"]));
 add("p4 both third profiles prove actual low4 one",all(physical4,["have hV2cases : V.2 2 = 0 ∨ V.2 2 = 9","have hVlow4one : (V.2 3 + (V.2 2 + 1) / 10) / 10 = 1","rw [hV3ten]"]));
 add("p4 R fifth bound from exact V carry",all(physical4,["have hR4bound : R.2 4 ≤ 10","exact Nat.add_le_add hm hVcut4bound","high_one_le_ten_fifth (R.2 4) (carry R.2 (R.1 - 5))","hR4bound hRcut5bound (hRhigh4.symm.trans hRcut4one)"]));
 add("p4 fifth output support exact",all(physical4,["have hanswer : Q.2 4 = 0 ∨ Q.2 4 = 1 ∨ Q.2 4 = 9","rw [hQeq] at hanswer"]));
 add("actual width and time argument is internal",all(time,["(actual196_head74_third_support t q W ht hq h0 h1).1","have hW6 : 6 ≤ W","DecimalWidthGrowth.numeric196_width_bounds t","canonical_columns_agree (orbit 196 t) e q N W he hq","have hu : 2 * W ≤ t + 7 := hNW ▸ hupper","have ht5 : 5 ≤ t"]));
 add("actual time four uses proven subtraction room",all(actual,["actual_head749_room t q W ht hq h0 h1 h2","canonical_exists (orbit 196 (t - 4))","← LychrelCertificates.orbit_add 196 (t - 4) 4","Nat.sub_add_cancel ht4"]));
 add("actual canonical ancestor and iterated row are identical",all(actual,["let s : Nat → Nat := columnSum p L","iterPairs_representation (orbit 196 (t - 4)) p s L 4 hp (fun _ _ => rfl)","(orbit (orbit 196 (t - 4)) 4) e q (iterPairs s L 4).1 W he hq'","exact (hrep i hi').symm.trans (hcols i hi')"]));
 add("actual filter applies exact six physical arguments",actual.includes("four_step_head749_extra_predecessor_filter s L ha hp0 hp1 hp2"));
 add("actual final fourth fifth transport within derived width",all(actual,["hagree 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hW5)","hagree 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hW5)"]));
 add("public proofs have zero omega",!/\bomega\b/.test(between("theorem four_step_head749_extra_predecessor_filter","\n/- The extra ancestor")+actual));
 add("accepted upper numeric bound API present",I.providers.foundation.content.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 add("canonical agreement width and column API present",I.providers.prefix.content.includes("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"));
 add("Head312 matrix exact linked widths and clock",I.providers.head312.content.includes("4 ≤ A ∧ 5 ≤ W ∧ B = A ∧ W = A + 1 ∧\n  carry s A = 0 ∧ carry u B = 1"));
 add("author correction pair agrees with actual source",D.delta.corrected_source.commit===I.source.commit&&D.delta.corrected_source.sha256===I.source.pin.sha256&&D.api.paired_snapshot===I.source.commit);
 add("author correction preserves the original pair",D.delta.original_source.commit===I.originalSource.commit&&D.api.previous_source_pair===I.originalSource.commit);
 add("author correction types agree with exact original types",JSON.stringify(D.api.full_public_types)===JSON.stringify(I.authorApi.full_public_types));
 add("author final readback source audit bindings match",D.receipt.readbacks[0].git_blob_sha1===I.source.pin.git_blob&&D.receipt.readbacks[1].git_blob_sha1===I.audit.pin.git_blob);
 return checks;
}

function reviewExtraPredecessorSource(I, D, U, G) {
  const first = extraBase(I, U, G);
  const second = extraWiring(I, D, U, G);
  const checks = first.checks.concat(second);
  return { ...first, checks, passed: checks.filter(c => c.pass).length, failed: checks.filter(c => !c.pass) };
}
