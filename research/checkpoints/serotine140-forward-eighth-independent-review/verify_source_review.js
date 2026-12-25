function reviewForwardEighth(i,pin){
const checks=[],add=(id,ok,detail)=>checks.push({id,pass:Boolean(ok),detail});
const eq=(id,a,b)=>add(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
const S=i.source.content,A=i.audit.content,P=i.provider.content,F=i.foundation.content,B=i.boundary.content,T=i.alignment.content;
const module="P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighthProfile",endpoint="nine_step_nine_nine_eighteen_eighth_tail_profile",fqn=module+"."+endpoint;
const norm=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.git_blob_sha1});
function decls(s){
const ms=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
return ms.map((m,j)=>{let end=j+1<ms.length?ms[j+1].index:s.indexOf("#print axioms",m.index);if(end<0)end=s.length;
let b=s.slice(m.index,end);const c=b.indexOf("\n/--");if(c>=0)b=b.slice(0,c);b=b.trimEnd()+"\n";
return{name:m[2],private:!!m[1],offset:m.index,body:b,pin:pin(b)};});}
function rawType(s,name){const marker="theorem "+name,pos=s.indexOf(marker);if(pos<0)throw new Error("Missing "+name);
const tail=s.slice(pos+marker.length),d=/ :=[ \t]*by(?:\s|$)/.exec(tail);if(!d)throw new Error("No outer delimiter "+name);return tail.slice(0,d.index+1);}
const ds=decls(S),ps=decls(P),get=n=>{const d=ds.find(d=>d.name===n);if(!d)throw new Error("Missing "+n);return d.body;};
for(const [role,obj] of Object.entries({source:i.source,audit:i.audit,provider:i.provider,boundary:i.boundary,alignment:i.alignment,foundation:i.foundation}))eq("identity."+role,pin(obj.content),norm(obj.pin));
eq("paired.source",pin(S),{bytes:23402,sha256:"3351d994f9f829a7484d5a12427288c949f9d2f0a6122d28963b0fc041b8a270",git_blob:"fc875a7e8ef65bfccd6cb2b931b11027bee3d838"});
eq("paired.audit",pin(A),{bytes:2007,sha256:"d0aebc4f73b7ee368ee5c0d420562689c71d503703eb1831b09e2148779b3b94",git_blob:"bb1608fc9078119b88e37a663ae7f76b4d35a514"});
eq("source.imports",[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure"]);
eq("audit.imports",[...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]);
eq("source.module",S.match(/^namespace (.+)$/m)[1],module);eq("source.end",S.match(/^end (.+)$/m)[1],module);
const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
eq("source.options",S.match(/^set_option .+$/gm),opts);eq("audit.options",A.match(/^set_option .+$/gm),opts);
eq("source.public.names",ds.filter(d=>!d.private).map(d=>d.name),[endpoint]);eq("source.declaration_count",ds.length,22);eq("source.private_count",ds.filter(d=>d.private).length,21);
eq("source.axiom_command",S.match(/^#print axioms .+$/gm),["#print axioms "+endpoint]);eq("audit.axiom_command",A.match(/^#print axioms .+$/gm),["#print axioms "+fqn]);
const codeOnly=(S+"\n"+A).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
add("source.no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b|^#eval\b/m.test(codeOnly),"No proof hole, new axiom, native_decide or runtime evaluation.");
const raw=rawType(S,endpoint),trim=raw.trim(),em=/^example\b/m.exec(A),at=A.slice(em.index+em[0].length),ad=/ :=[ \t]*by(?:\s|$)/.exec(at),auditRaw=at.slice(0,ad.index+1);
eq("api.raw_type_exact",raw,auditRaw);eq("api.raw_type_bytes",pin(raw).bytes,1413);eq("api.trim_type_bytes",pin(trim).bytes,1407);
eq("api.documented_raw_type",raw,i.api.full_public_type);eq("api.documented_audit_type",auditRaw,i.api.full_expanded_type);eq("api.documented_type_identity",pin(raw),norm(i.api.full_public_type_pin));
const caller=raw.slice(0,raw.indexOf(" :\n")),priorRaw=rawType(P,"nine_step_nine_nine_eighteen_seventh_tail_profile");
eq("api.caller_bytes",pin(caller).bytes,648);eq("api.original_caller",caller,i.api.original_argument_block);eq("api.caller_hash",pin(caller),norm(i.api.original_argument_block_pin));
eq("api.same_prior_eleven_callers",caller,priorRaw.slice(0,priorRaw.indexOf(" :\n")));
eq("api.caller_order",[...caller.matchAll(/\(([A-Za-z_][A-Za-z0-9_]*)\s*:/g)].map(m=>m[1]),["s","L","ha","hL","hclock","hheads","hthird","_hterminal","hs3","hs4","hq3"]);
eq("api.audit_application",A.match(/  exact ([^\n]+)/)[1],endpoint+" s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3");eq("api.audit_example_count",(A.match(/^example\b/gm)||[]).length,1);
add("api.four_result_guards",raw.includes(":\n    s 5 = 1 → (iterPairs s L 6).2 4 = 18 → s 6 = 9 → s 7 = 9 →"),"All four guards remain after the original result colon.");
add("api.no_ninth_coefficient_guard",!/\bs 8\b/.test(raw),"No initial coefficient8 premise.");
const letBindings=["let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2","let W : Nat → Nat := fun k => (iterPairs s L k).1","let V : Nat → Nat := fun k => R k 7","let G : Nat → Nat := fun k => carry (R k) (W k - 8)"];
letBindings.forEach((x,j)=>add("api.actual_let."+j,raw.includes(x),x));add("api.inner_lets_preserved",(raw.match(/ := /g)||[]).length===4,"All four inner let assignments remain in the extracted full type.");
const conclusions=["9 ≤ L ∧ G 0 = 1 ∧ G 1 = 1 ∧ G 2 = 0","V 1 = 9 ∧ V 2 = 9 ∧ V 3 = 9","(G 3 = 1 → G 4 = 0)","V 4 = 16 + G 3","V 5 = 13 + 2 * G 3 + G 4","V 6 = 6 + 4 * G 3 + 2 * G 4 + G 5","V 7 = (V 6 + 1) % 10 + 8 + (V 6 + G 6) / 10","V 8 = (V 7 + 1) % 10 + (V 7 + G 7) % 10","V 8 ≤ 14","(V 6 = 6 ∨ V 6 = 7 ∨ V 6 = 9 ∨ V 6 = 10 ∨ V 6 = 11)","(V 6 = 9 → G 6 = 1)","(G 4 = 1 → G 5 = 1 ∧ G 6 = 1)"];
conclusions.forEach((x,j)=>add("api.conclusion."+j,raw.includes(x),x));
eq("inventory.names",ds.map(d=>d.name),i.reuse.all_declaration_pins.map(x=>x.name));
for(let j=0;j<ds.length;j++){const d=ds[j],a=i.reuse.all_declaration_pins[j];eq("inventory."+d.name,{name:d.name,visibility:d.private?"private":"public",offset_utf16:d.offset,...d.pin},{name:a.name,visibility:a.visibility,offset_utf16:a.offset_utf16,...norm(a)});}
const copies=["following_column_laws","small_with_bit_quotient","high_digit_cut","nine_bit_quotient","eighteen_residue"];
eq("reuse.names",i.reuse.copied_private_blocks.map(x=>x.name),copies);
for(const n of copies){const nb=get(n),pb=ps.find(d=>d.name===n).body,r=i.reuse.copied_private_blocks.find(d=>d.name===n);eq("reuse.actual_source."+n,nb,pb);eq("reuse.recorded_source."+n,nb,r.body);eq("reuse.identity."+n,pin(nb),norm(r));}
const core=get("eighth_profile_of_rows"),pub=get(endpoint);
add("core.no_iterPairs",!core.includes("iterPairs"),"Opaque row and width functions in the entire private core.");add("core.no_omega",!/\bomega\b/.test(core),"No omega in private core.");add("public.no_omega",!/\bomega\b/.test(pub),"No omega in public wrapper.");

const coreFacts={
actual_admissibility:["(hr : ∀ k : Nat, Admissible (W k) (R k))"],
actual_width:["(hwidth : ∀ k : Nat, 9 ≤ W k)"],
actual_successors:["(hnext : ∀ k : Nat, R (k + 1) = nextColumns (R k) (W k))","(hwidth_step : ∀ k : Nat, W (k + 1) = nextWidth (R k) (W k))"],
bit_bounds:["carry_bounded (R k) (W k) (hr k).2.2.1 i","(Nat.le_trans hi (hwidth k))","(Nat.sub_le (W k) 7)","(Nat.sub_le (W k) 8)"],
next_row_rewrite:["have h := following_column_laws (R k) (W k) i (hr k) hi\n    rw [← hnext k] at h\n    exact h"],
boundary_low8:["have hl38 : carry (R 3) 8 = 0 := by\n      change (V 3 + carry (R 3) 7) / 10 = 0\n      rw [hV3, hl37]"],
boundary_growing_width:["W 4 = nextWidth (R 3) (W 3) := hwidth_step 3","_ = W 3 + 1 := by simp only [nextWidth, if_neg hnot]"],
boundary_exact_call:["(R 3) (W 3) (hr 3) hg3 7\n        (Nat.lt_of_lt_of_le (by decide : 7 < 9) (hwidth 3))\n        hV3 hl38 hG31"],
boundary_transport:["rw [← hnext 3] at h\n    change carry (R 4) ((W 3 + 1) - 8) = 0 at h\n    change carry (R 4) (W 4 - 8) = 0\n    rw [hw4]\n    exact h"],
terminal_actual_row8_row9:["(hG 8) ((hv 8).2.1 hg8)","(hterminal 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) (hwidth 9)))"],
terminal_row8_bound:["((hr 8).2.2.1 7\n        (Nat.lt_of_lt_of_le (by decide : 7 < 9) (hwidth 8)))"],
terminal_eight_exclusion:["exact eighth_cannot_eight (G 6) (G 7) (V 7) (V 8)\n      (hG 6) (hG 7) h hV8 hV8small"],
terminal_nine_upper:["exact eighth_nine_requires_upper (G 6) (G 7) (V 7) (V 8)\n      (hG 6) (hG 7) h hV8 hV8small"],
terminal_middle_cut:["(hG 3) (hG 5) hport hV6 hV6ne8 hG41","exact ⟨hG51, hV6nine hV69⟩"],
row6_actual_quotient:["rw [hl67, hU6, eighteen_residue (F 6) (hF 6), ← (hv 6).1] at h"]
};
for(const [id,xs] of Object.entries(coreFacts))add("core."+id,xs.every(x=>core.includes(x)),xs);
const coords=["let Y : Nat → Nat := fun k => R k 4","let Z : Nat → Nat := fun k => R k 5","let U : Nat → Nat := fun k => R k 6","let V : Nat → Nat := fun k => R k 7","let C : Nat → Nat := fun k => carry (R k) (W k - 5)","let E : Nat → Nat := fun k => carry (R k) (W k - 6)","let F : Nat → Nat := fun k => carry (R k) (W k - 7)","let G : Nat → Nat := fun k => carry (R k) (W k - 8)"];
coords.forEach((x,j)=>add("core.coordinates."+j,core.includes(x),x));
const clock=[0,1,0,1,0,0,1,0,0];
for(let k=0;k<clock.length;k++)add("core.clock."+k,core.includes("have hg"+k+" : carry (R "+k+") (W "+k+") = "+clock[k]+" := hclock ⟨"+k+", by decide⟩"),{row:k,whole_carry:clock[k]});
for(const [name,col] of [["hz",5],["hu",6],["hv",7]]){const st=core.indexOf("have "+name+" (k : Nat)"),end=core.indexOf("\n  have ",st+1),sec=core.slice(st,end);add("core.column_law."+name,sec.includes("laws k "+(col-1)+" (Nat.lt_of_lt_of_le (by decide : "+col+" < 9) (hwidth k))"),{coefficient:col,reflected_cut_subtraction:col+1});}
const pubFacts={
result_guards:["intro hs5 hq4 hs6 hs7"],
original_alignment:["s L ha hL hclock6 hheads hthird).1"],
provider_E0:["s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hs5 hq4"],
provider_seventh:["s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hs5 hq4 hs6"],
guard_s7_applied:["obtain ⟨hL9, hF1, hU6⟩ := hseven hs7"],
profile_projection:["obtain ⟨_hL8, hE2, _hE4, hE5, hZ6, _hE7, _hE8,\n    hF2, _hF4, hF5, _hU6formula, hseven⟩ := hprofile"],
F5_transport:["have hF5one := hF5.trans hF1"],
admissibility_qualified:["CarryHistory.iterPairs_admissible s L k ha"],
all_widths_from_same_initial:["Nat.le_trans hL9 (history_width_ge s L k)"],
actual_successor_definitions:["have hnext (k : Nat) : R (k + 1) = nextColumns (R k) (W k) := rfl","have hwidth_step (k : Nat) : W (k + 1) = nextWidth (R k) (W k) := rfl"],
core_application:["exact eighth_profile_of_rows R W hr hwidth hnext hwidth_step hclock\n    ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩\n    hE0 hE2 hE5 hF1 hF2 hF5one hZ6 hU6 _hterminal"]
};
for(const [id,xs] of Object.entries(pubFacts))add("public."+id,xs.every(x=>pub.includes(x)),xs);
const providerSources=[T,P,P,B,S];
for(let j=0;j<i.api.provider_argument_maps.length;j++){const p=i.api.provider_argument_maps[j],name=p.endpoint.split(".").pop();
eq("provider.type."+name,rawType(providerSources[j],name).trim(),p.full_type.trim());eq("provider.type_pin."+name,pin(p.full_type),norm(p.full_type_pin));eq("provider.argument_count."+name,p.ordered_arguments.length,p.argument_count);}
add("foundation.nextWidth",F.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"),"Actual definition supplies monotonicity and growing width.");
add("foundation.iterPairs",F.includes(i.dependencies.foundation.iterPairs_definition),"Actual recurrence matches both rfl equations.");
add("foundation.iterPairs_admissible_namespace",F.indexOf("namespace CarryHistory")<F.indexOf("theorem iterPairs_admissible")&&F.indexOf("end CarryHistory",F.indexOf("namespace CarryHistory"))>F.indexOf("theorem iterPairs_admissible"),"Admissibility in CarryHistory; iterPairs definition in OverflowCarryNormalization.");
["theorem carry_bounded (q : Nat → Nat) (L : Nat)","theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)","theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)","theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)","theorem folded_delay_update (q : Nat → Nat) (L i : Nat)"].forEach((x,j)=>add("foundation.provider_header."+j,F.includes(x),x));
eq("dependencies.direct_imports",i.dependencies.direct_imports,["P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure"]);
for(const [j,obj] of [[0,i.provider],[1,i.boundary],[2,i.alignment]])eq("dependencies.actual_source."+j,norm(i.dependencies.direct_api_providers[j].source),pin(obj.content));
eq("provider.review.source",norm(i.providerReview.source),pin(P));eq("provider.review.audit",norm(i.providerReview.audit),pin(i.providerAudit.content));
add("provider.review.native_pending",i.providerReview.native_acceptance===false&&i.providerReview.checks_failed===0&&i.providerReview.blockers.length===0,"Genuine provider review reused without accepted-native inference.");
add("new_module.native_pending",i.api.native_acceptance===false&&i.api.current_object===null,"No fabricated current object or acceptance.");
return{schema:"p196-r140-independent-source-static-checks-v1",reviewed_commit:i.source.commit,module,endpoints:[fqn],checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,raw_public_type:raw,raw_expanded_type:auditRaw,canonical_type:trim,original_argument_block:caller,declarations:ds.map(({body,...d})=>d),source_axiom_commands:["#print axioms "+endpoint],audit_axiom_commands:["#print axioms "+fqn],scope:"Text identities, complete API framing, declaration reuse, provider applications and actual-history wiring only; no Lean execution or scalar census."};
}
