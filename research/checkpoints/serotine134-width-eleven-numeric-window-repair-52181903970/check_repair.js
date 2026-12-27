function checkRepair(I, H, applyRepair, invertRepair, declarations, numericWindow) {
 const records=[]; const check=(id,pass,details=null)=>records.push({id,pass:!!pass,details});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for (const name of ["source_before","source_after","audit","foundation"]) check("complete_pin."+name,same(H(I[name]),I.pins[name]));
 for (const [name,field] of [["original_source_binding","source_before"],["original_audit_binding","audit"],["foundation_binding","foundation"]]) {
   const b=I[name];check("actual_origin."+name,b.leaf.mode==="100644"&&b.leaf.type==="blob"&&b.leaf.sha===I.pins[field].git_blob&&b.leaf.size===I.pins[field].bytes);
   let sha=b.root_tree;let okay=true;
   for(const e of b.path_chain){okay=okay&&e.parent_tree_sha===sha;sha=e.sha;}
   check("actual_path_chain."+name,okay&&sha===b.leaf.sha&&b.path_chain.map(e=>e.path).join("/")===b.path);
 }
 check("frames.exact_count",I.frames.length===2);
 check("frames.forward_whole_source",applyRepair(I.source_before,I.frames)===I.source_after);
 check("frames.inverse_whole_source",invertRepair(I.source_after,I.frames)===I.source_before);
 for(const f of I.frames)check("frames.unique."+f.id,I.source_before.split(f.before).length===2&&I.source_after.split(f.after).length===2);
 const old=declarations(I.source_before),cur=declarations(I.source_after),pubs=cur.filter(x=>!x.private);
 check("surface.exact_old_new_count",old.length===11&&cur.length===13&&pubs.length===2);
 check("surface.only_two_new_private_helpers",same(cur.filter(x=>!old.some(y=>y.name===x.name)).map(x=>x.name),["value_lt_ten_pow","canonical_width_eleven_bounds"]));
 for(const d of old){
   const n=cur.find(x=>x.name===d.name);
   check("statement."+d.name,d.name==="finite_width_eleven_window"?n.private&&n.raw.includes("10000000000 ≤ orbit 7436")&&!n.raw.includes("decimalLength"):n.raw===d.raw);
 }
 const module="P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile";
 const examples=[...I.audit.matchAll(/^example\b/gm)].map(m=>I.audit.slice(m.index+7,I.audit.indexOf(":=",m.index)));
 for(let n=0;n<pubs.length;n++){
   const p=pubs[n],fq=module+"."+p.name;
   check("public."+n+".complete_raw",p.raw===I.raw_public_types[fq]&&examples[n]===p.raw);
   check("public."+n+".source_axiom_print",I.source_after.split("#print axioms "+fq).length===2);
   check("public."+n+".audit_axiom_print",I.audit.split("#print axioms "+fq).length===2);
 }
 check("audit.exact_original_authority",I.original_audit_binding.commit==="0deb5686023c895e8702182f240da76c662602a9"&&I.pins.audit.git_blob==="5ad29048cf16dc048520f891dc99a82ebf261728");
 check("source.no_holes_axioms_or_native_decide",!/(^|\s)(sorry|admit|axiom|native_decide)\b/m.test(I.source_after));
 check("source.import_unchanged",same(I.source_after.match(/^import .*$/gm),I.source_before.match(/^import .*$/gm)));
 check("source.options_unchanged",same(I.source_after.match(/^set_option .*$/gm),I.source_before.match(/^set_option .*$/gm)));
 check("source.comment_ordinary",I.source_after.includes("/- New numeric-bound certificate")&&!I.source_after.includes("/-- New finite certificate"));
 check("source.certificate_scoped_option",I.source_after.includes("set_option maxRecDepth 100000 in\nprivate theorem finite_width_eleven_window"));
 const window=cur.find(d=>d.name==="finite_width_eleven_window");
 check("certificate.Fin19_exact",window.raw.includes("∀ j : Fin 19,")&&window.raw.includes("(j : Nat) = 4 ∨ (j : Nat) = 5"));
 check("certificate.closed_primitive_decide",window.body.startsWith(":= by\n  decide")&&!window.raw.includes("decimalLength"));
 const profile=cur.find(d=>d.name==="actual196_width_eleven_profile").body;
 check("transport.same_j",profile.includes("let j : Fin 19 := ⟨k - 15, by omega⟩")&&profile.includes("3 + (12 + (j : Nat)) = k"));
 check("transport.same_orbit_value",profile.includes("rw [← orbit_from_three (12 + (j : Nat)), hclock]\n    exact canonical_width_eleven_bounds (orbit 196 k) d hcanon"));
 check("transport.original_width_apis",profile.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&profile.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
 check("transport.original_clock_bounds",profile.includes("have hklo : 15 ≤ k")&&profile.includes("have hkhi : k ≤ 33"));
 check("helpers.value_successor_bound",cur.find(d=>d.name==="value_lt_ten_pow").body.includes("Nat.mul_le_mul_right (10^L) htop")&&cur.find(d=>d.name==="value_lt_ten_pow").body.includes("rw [Nat.pow_succ]"));
 check("helpers.canonical_lower_and_upper",cur.find(d=>d.name==="canonical_width_eleven_bounds").body.includes("hc.2.2.1")&&cur.find(d=>d.name==="canonical_width_eleven_bounds").body.includes("value_lt_ten_pow d 11 hc.2.1")&&cur.find(d=>d.name==="canonical_width_eleven_bounds").body.includes("simpa only [hc.2.2.2] using And.intro hl hu"));
 for(const text of ["def value (d : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | L + 1 => value d L + d L * 10 ^ L","def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n","theorem numeric196_width_bounds (K : Nat) :","theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)","theorem value_injective (a b : Nat → Nat) (L : Nat)"])check("foundation."+text.split("\n")[0],I.foundation.includes(text));
 const rows=numericWindow();
 check("numeric.complete_saved_rows",same(rows,I.numeric_window_rows));
 check("numeric.exact19_indices",rows.length===19&&rows.every((r,j)=>r.j===j&&r.clock196===15+j&&r.orbit7436_offset===12+j));
 check("numeric.only_two_width11_values",same(rows.filter(r=>r.inside).map(r=>[r.j,r.value]),[[4,"16403234045"],[5,"70446464506"]]));
 for(const r of rows)check("numeric.closed_implication.j"+r.j,!r.inside||r.conclusion,{clock:r.clock196,value:r.value});
 check("status.source_only",I.native_acceptance===false&&I.lean_processes===0&&I.original_requests===0);
 check("diagnostic.no_log_body",I.diagnostic.terminal_body_read===false&&!Object.hasOwn(I.diagnostic,"terminal_body"));
 const failed=records.filter(r=>!r.pass);return {schema:"p196-width-eleven-numeric-window-repair-check-v1",status:failed.length?"AUTHOR_CHECK_FAILED":"AUTHOR_REPAIR_CHECK_PASS_NATIVE_PENDING",checks_passed:records.length-failed.length,checks_failed:failed.length,lean_processes:0,native_acceptance:false,records};
}
