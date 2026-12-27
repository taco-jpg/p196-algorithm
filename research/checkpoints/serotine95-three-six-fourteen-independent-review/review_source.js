function reviewThreeSixFourteen(I, parse, pin) {
  const checks=[];
  const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const stable=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):x);
  const same=(a,b)=>stable(a)===stable(b);
  const pinEq=(text,p)=>{const q=pin(text);return ["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
  const doc=n=>JSON.parse(I.documents[n].content);
  const api=doc("API_BINDINGS.json"), assembly=doc("SOURCE_ASSEMBLY.json"), reuse=doc("REUSE_AND_DEPENDENCY_BINDINGS.json"), history=doc("SAME_HISTORY_DERIVATION.json"), manifest=doc("AUTHOR_INPUTS_MANIFEST.json");
  const C=JSON.parse(I.author_input_parts.map(x=>x.content).join(""));
  const s=I.source.content,a=I.audit.content, ds=parse(s), pub=ds.filter(x=>!x.private);
  const get=n=>ds.find(x=>x.name===n);
  const module="P196.Actual196NongrowthAdjacency.ThreeSixFourteenIncomingObstruction";
  const ep=module+".actual196_three_six_fourteen_impossible";
  const globals="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal";
  const gep=globals+".actual196_outer_one_tail";
  const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
  const rawExpected="\n    (k W : Nat) (d : Nat → Nat)\n    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 3)\n    (h1 : columnSum d W 1 = 6) (h2 : columnSum d W 2 = 14) : False ";
  add("exact immutable pair",I.pair==="0e1570bf0ce68dff562be220a53e562263d7e21f");
  add("exact author documents and final",I.docs_commit==="c1bc29ce7ff7b7049d95effe61fa6c58bfc71c4e"&&I.author_final==="9631f9855bf7e9647c36207a48f4a2de280eaf02");
  for(const role of ["source","audit"]){
    const r=I[role],p=pin(r.content);
    add(role+" complete three-way text pin",pinEq(r.content,r)&&p.git_blob===r.api_git_blob&&r.complete===true);
    add(role+" current paired origin",r.commit===I.pair&&api[role].commit===I.pair&&C.candidate[role+"_commit"]===I.pair);
    add(role+" exact API pin and Git aliases",pinEq(r.content,api[role])&&api[role].git_blob===api[role].git_blob_sha1);
    add(role+" author input exact source and path",C.candidate[role]===r.content&&C.candidate[role+"_path"]===r.path&&api[role].path===r.path);
  }
  add("source exact expected digest",pin(s).bytes===8767&&pin(s).git_blob==="2c2ea822d059ff85642a0cb2fd9a8f27b6e87a4f"&&pin(s).sha256==="6f3ebdeb4284931f47d3f2f82392d840e275748fccbbe0678c73f7b09fd71d1a");
  add("audit exact expected digest",pin(a).bytes===729&&pin(a).git_blob==="362aad566fe056441a725fd935c0e772803a05f1"&&pin(a).sha256==="a448e2a7f607565042e37dc80c14785047c95bb05ee6d3b1c2fe6fb75eaf0450");
  add("thirteen declarations and twelve private",ds.length===13&&ds.filter(x=>x.private).length===12);
  add("one complete public endpoint",pub.length===1&&module+"."+pub[0].name===ep&&same(api.endpoints,[ep]));
  add("source exact namespace",same(s.match(/^namespace .+$/gm),["namespace "+module])&&s.endsWith("end "+module+"\n"));
  add("two exact direct imports",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import "+globals])&&same(api.direct_imports,["P196.Foundations.LychrelDigitSums",globals]));
  add("audit imports only selected module",same(a.match(/^import .+$/gm),["import "+module]));
  for(const [role,text] of [["source",s],["audit",a]]){
    add(role+" standalone namespace openings",same(text.match(/^open .+$/gm),["open DecimalDigits FoldedDecimal Lychrel196"]));
    for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])add(role+" strict option "+opt,text.includes("set_option "+opt+"\n"));
    add(role+" no proof escape or linter disabling",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx|set_option\s+linter\./.test(text));
    add(role+" exact public axiom print",same(text.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
  }
  add("source axiom print inside namespace",s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+module));
  const examples=[...a.matchAll(/^example\b/gm)], araw=a.slice(examples[0].index+7,a.indexOf(":=",examples[0].index));
  const raw=pub[0].raw_type;
  add("single standalone full-type example",examples.length===1);
  add("public literal full type",raw===rawExpected);
  add("audit literal full type equality",araw===raw&&araw===rawExpected);
  add("raw and trimmed byte lengths",pin(raw).bytes===204&&pin(raw.trim()).bytes===198&&api.raw_type_bytes===204&&api.trimmed_type_bytes===198);
  for(const [map,value] of Object.entries({raw_public_types:raw,raw_expanded_types:araw,full_public_types:raw.trim(),full_expanded_types:araw.trim()}))add("exact documentary "+map,same(api[map],{[ep]:value}));
  add("full nine caller argument order",same(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===9&&same(C.candidate.explicit_arguments,args));
  add("full literal application and no extra premise",a.includes("exact "+ep+" "+args.join(" ")+"\n")&&api.explicit_imported_types===1&&api.raw_public_and_audit_byte_identical===true);
  add("author raw type pins",C.candidate.raw_type===raw&&pinEq(raw,C.candidate.raw_type_pin)&&pinEq(raw.trim(),C.candidate.trim_type_pin));
  for(const [name,r] of Object.entries(I.documents)){
    add("complete author file pin "+name,r.complete===true&&pinEq(r.content,r)&&pin(r.content).git_blob===r.api_git_blob);
    if(name!=="PUBLICATION_READBACK.json")add("document exact author commit/path "+name,r.commit===I.docs_commit&&I.publication.docs.files.some(x=>x.path===r.path&&x.git_blob===r.git_blob&&x.status==="added"));
  }
  add("eight complete author input parts",I.author_input_parts.length===8&&manifest.parts.length===8);
  for(let n=0;n<I.author_input_parts.length;n++){
    const r=I.author_input_parts[n],m=manifest.parts[n];
    add("input part exact text/pin/order "+n,pinEq(r.content,m)&&pinEq(r.content,r)&&r.name===m.path&&r.complete===true&&r.api_git_blob===m.git_blob);
    add("input part actual documentary path "+n,r.commit===I.docs_commit&&I.publication.docs.files.some(x=>x.path===r.path&&x.git_blob===r.git_blob&&x.status==="added"));
  }
  add("complete reconstructed input pin",pinEq(I.author_input_parts.map(x=>x.content).join(""),manifest.whole)&&manifest.candidate_pair===I.pair);
  add("author candidate exact assembly part bindings",Object.keys(C.candidate.assembly).every(k=>same(C.candidate.assembly[k],assembly[k])));
  const reconstructed=assembly.preamble+assembly.literal_donors.map(x=>x.text).join("")+assembly.new_growing_proof+assembly.public_header+assembly.public_proof+assembly.postamble;
  add("complete source assembly exact",reconstructed===s&&assembly.exact===true&&pinEq(s,assembly.source_pin));
  add("eleven exact private donor descriptors",reuse.private_literal_donor_count===11&&reuse.literal_donors.length===11&&same(reuse.literal_donors,assembly.literal_donors));
  const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition","growing_head_small","ng_zero_zero","ng_zero_one_up_to_eight"];
  add("ordered donor declaration names",same(assembly.literal_donors.map(x=>x.name),donorNames));
  for(let n=0;n<assembly.literal_donors.length;n++){
    const d=assembly.literal_donors[n],key=n===10?"small_ng_source":"generic_source",origin=C.providers[key],old=parse(origin.text).find(x=>x.name===d.name),now=get(d.name);
    add("donor exact full copied code "+d.name,!!old&&!!now&&old.text===d.text.trimEnd()&&now.text===d.text.trimEnd()&&now.private&&s.includes(d.text));
    add("donor exact physical source "+d.name,same(d.origin,origin.origin)&&same(d.whole_source_pin,origin.pin));
  }
  add("new private declaration exact full block",get("growing_three_six_fourteen_impossible").text===assembly.new_growing_proof.trimEnd());
  add("public declaration exact assembly",pub[0].text===(assembly.public_header+assembly.public_proof).trimEnd());
  add("exact two new declaration names",same(ds.filter(x=>!donorNames.includes(x.name)).map(x=>x.name),["growing_three_six_fourteen_impossible","actual196_three_six_fourteen_impossible"]));
  add("eleven complete fresh provider reads",Object.keys(C.providers).length===11&&Object.keys(I.fresh_provider_reads).length===11);
  for(const [key,p] of Object.entries(C.providers)){
    const r=I.fresh_provider_reads[key],q=pin(p.text);
    add("provider whole input pins "+key,pinEq(p.text,p.pin)&&q.git_blob===p.returned_git);
    add("provider actual fresh origin/pins "+key,!!r&&r.commit===p.origin.commit&&r.path===p.origin.path&&["bytes","sha256","git_blob"].every(k=>r[k]===q[k])&&r.api_git_blob===q.git_blob&&r.complete===true&&r.exact_author_input===true);
  }
  for(const [key,binding] of [["generic",reuse.accepted_generic_source],["small_ng",reuse.accepted_small_ng_source]]){
    const sp=C.providers[key+"_source"],rp=C.providers[key+"_acceptance"],receipt=JSON.parse(rp.text),saved=receipt.accepted.find(x=>x.module===C.selected_accepted_records[key].module);
    add("accepted donor exact whole-source binding "+key,same(binding.origin,sp.origin)&&same(binding.pin,sp.pin)&&same(binding.receipt_origin,rp.origin)&&same(binding.receipt_pin,rp.pin));
    add("accepted donor exact selected original record "+key,same(saved,C.selected_accepted_records[key])&&same(saved,binding.selected_saved_record));
    add("accepted donor exact native source identity "+key,saved.source_sha256===sp.pin.sha256&&saved.source_bytes===sp.pin.bytes);
    add("accepted donor three successful stages "+key,saved.status==="STANDALONE_ACCEPTED_MODULE"&&saved.stage_receipts.length===3&&saved.stage_receipts.every(x=>x.status==="PASS"));
    add("accepted donor permissible observed axioms "+key,Object.values(saved.observed_axioms).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  }
  const gs=C.providers.global_source,ga=JSON.parse(C.providers.global_acceptance.text),gi=JSON.parse(C.providers.global_intake.text),gm=gi.modules.find(x=>x.module===globals),gb=JSON.parse(C.providers.global_import_bindings.text).modules.find(x=>x.expected.module===globals),gpub=parse(gs.text).find(x=>x.name==="actual196_outer_one_tail"),gr=reuse.direct_public_provider;
  add("Global accepted original record exact",same(ga,C.selected_accepted_records.global)&&same(ga,gr.selected_record));
  add("Global exact source digest accepted",ga.source_bytes===gs.pin.bytes&&ga.source_sha256===gs.pin.sha256&&ga.status==="STANDALONE_ACCEPTED_MODULE");
  add("Global accepted intake exact successful schema",gi.schema==="p196-outer-one-original-byte-intake-review-v1"&&gi.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&gi.checks_failed===0&&gi.blockers.length===0);
  add("Global selected intake source/acceptance pins",["bytes","sha256","git_blob"].every(k=>gm.source[k]===gs.pin[k]&&gm.accepted_module[k]===C.providers.global_acceptance.pin[k]));
  add("Global exact used public type",gpub.raw_type===C.global_public_api.raw_type&&gpub.raw_type===gr.raw_type&&gpub.raw_type.trim()===gm.full_public_types[gep]);
  add("Global exact five caller interface",same(C.global_public_api.argument_order,["t","d","W","hc","hzero"])&&same(gr.argument_order,["t","d","W","hc","hzero"])&&C.global_public_api.positive_time_premise===false&&C.global_public_api.width_premise===false);
  add("Global direct source import and application",s.includes("import "+globals+"\n")&&pub[0].text.includes(gep+"\n        (k-1) r L hprev hp0n")&&!ds.some(x=>x.name==="actual196_outer_one_tail"));
  add("Global exact same-row projection",C.global_public_api.application==="(k-1) r L hprev hp0n"&&pub[0].text.includes("have hbound := hglobal.1")&&gpub.raw_type.includes("columnSum d W 1 ≤ 10"));
  add("Global no copied public body or extra guards",gr.body_copied===false&&gr.extra_positive_clock_guard===false&&gr.extra_width_guard===false);
  add("Global prior old-import original source binding",["bytes","sha256","git_blob"].every(k=>gb.source_member[k]===gs.pin[k])&&gb.source_member.commit===gs.origin.commit&&gb.source_member.path===gs.origin.path);
  add("Global prior old-import intake binding",["bytes","sha256","git_blob"].every(k=>gb.intake_review[k]===C.providers.global_intake.pin[k])&&gb.intake_review.commit===C.providers.global_intake.origin.commit);
  add("Global stored object metadata matches acceptance",gb.object.bytes===ga.object.bytes&&gb.object.sha256===ga.object.sha256&&gm.object.bytes===ga.object.bytes&&gm.object.sha256===ga.object.sha256);
  add("Global actual used axioms",same([...gm.observed_axioms[gep]].sort(),["Classical.choice","Quot.sound","propext"])&&same(gm.observed_axioms[gep],ga.observed_axioms[gep]));
  for(let n=0;n<3;n++){
    const p=C.providers["global_stage_"+n],st=JSON.parse(p.text),ir=gm.stage_receipts[n],ar=ga.stage_receipts[n];
    add("Global saved stage whole binding "+n,["bytes","sha256","git_blob"].every(k=>p.pin[k]===ir[k])&&p.origin.commit===ir.carrier_commit&&p.origin.path===ir.carrier_path&&ar.sha256===p.pin.sha256);
    add("Global saved stage success "+n,st.module===globals&&st.kind===["compile","replay","audit"][n]&&st.status==="PASS"&&st.returncode===0&&st.timed_out===false&&st.interrupted===false&&ar.status==="PASS");
    add("Global stage source unchanged "+n,st.source_hashes_before[globals]===gs.pin.sha256&&st.source_hashes_after[globals]===gs.pin.sha256);
  }
  add("complete Foundation source pin",pinEq(I.foundation.content,I.foundation)&&I.foundation.bytes===218799&&I.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.foundation.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  for(const n of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","columnSum_symmetric","decimalLength_of_canonical","value_injective","canonical_exists"])add("Foundation actual API "+n,new RegExp("(?:theorem|def) "+n+"\\b").test(I.foundation.content));
  const p=pub[0].text,g=get("growing_three_six_fourteen_impossible").text,ap=get("actual_predecessor").text;
  add("width-four reflection before predecessor selection",p.includes("have hi : W-1-1 = 2 := by omega")&&p.includes("rw [hi,h1,h2] at hs")&&p.indexOf("have hW5")<p.indexOf("actual_predecessor k W d hk hcanon hW5"));
  add("one SAME actual canonical predecessor",p.includes("obtain ⟨r,L,hprev,ha,hL,_hstep,hcols⟩")&&(p.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1&&ap.includes("Canonical (orbit 196 (k-1)) a L"));
  add("complete all-column join and exact next width",ap.includes("nextWidth (columnSum a L) L = W")&&ap.includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i"));
  add("all three SAME emitted cells",["(hcols 0 (by omega)).trans h0","(hcols 1 (by omega)).trans h1","(hcols 2 (by omega)).trans h2"].every(x=>p.includes(x)));
  add("predecessor width4 guard retained",ap.includes("4 ≤ L")&&g.includes("(hL : 4 ≤ L)"));
  add("complete incoming-mode split",p.includes("by_cases hng : carry (columnSum r L) L = 0")&&p.includes("have hg : carry (columnSum r L) L = 1 := by omega")&&p.includes("carry_bounded (columnSum r L) L ha.2.2.1 L (Nat.le_refl L)"));
  add("NG accepted first cell actual row",p.includes("ng_cell (columnSum r L) L 0 0 0 3")&&p.includes("ng_zero_zero (columnSum r L 0) 3")&&p.includes("have hp0n : columnSum r L 0 = 1"));
  add("NG accepted second cell actual row",p.includes("ng_cell (columnSum r L) L 1 0 1 6")&&p.includes("ng_zero_one_up_to_eight (columnSum r L 1) 6")&&p.includes("have hp1n : columnSum r L 1 = 13"));
  add("G exact first cell gives12 and low1",g.includes("growing_head_small (p 0) (carry p 1) (carry p (L-1)) 3")&&g.includes("have hp0n : p 0 = 12 := by omega"));
  add("G second/high quotient SAME row",g.includes("high_transition p L 1 ha")&&g.includes("6 = (p 1 + 1)%10 + (12 + carry p (L-1))%10"));
  add("G retains both reflected bit values",g.includes("carry p (L-1) = 0 ∨ carry p (L-1) = 1")&&g.includes("p 1 = 3+9*carry p (L-1)"));
  add("G explicit bounded third delayed residue",g.includes("have hdelay : (p 1 + carry p (L-2))%10 ≤ 4")&&g.includes("have hrem : (p 2 + carry p 2)%10 < 10"));
  add("G complete third equation with both residues",g.includes("14 = (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10")&&g.endsWith("  omega"));
  add("G public application uses same predecessor and cells",p.includes("exact growing_three_six_fourteen_impossible\n      (columnSum r L) L ha hL hg ht0 ht1 ht2"));
  add("documented SAME join and no prior positive guard",history.same_predecessor.selection_count===1&&history.nongrowing.no_extra_predecessor_positive_guard===true&&history.growing.both_reflected_arms_retained===true&&history.conclusion==="False");
  add("candidate native and Lean execution explicitly pending",api.native_acceptance===false&&api.lean_parse_verified===false&&C.native_acceptance===false&&C.lean_parse_verified===false);
  add("author shared contribution is disclosed",reuse.source_discovery.includes("Root95")&&reuse.source_discovery.includes("R134"));
  add("no scalar census or accepted proof rerun",reuse.new_scalar_diagnostics===0&&reuse.accepted_proof_executions===0&&I.reviewer_context.scalar_census_invocations===0&&I.reviewer_context.accepted_proof_reexecutions===0&&I.reviewer_context.author_checks_executed_here===false);
  add("review limited to static source and saved texts",["native_actions","original_endpoint_actions","original_log_requests","binary_reads","ref_mutations","intake_actions"].every(k=>I.reviewer_context[k]===0)&&I.reviewer_context.current_five_edited===false&&I.reviewer_context.p196_status==="UNDECIDED");
  const pm=I.publication;
  add("actual pair/doc/final chain",pm.pair.sha===I.pair&&pm.docs.sha===I.docs_commit&&pm.final.sha===I.author_final&&same(pm.docs.parents,[I.pair])&&same(pm.final.parents,[I.docs_commit]));
  add("pair exactly source and audit additions",pm.pair_compare.files.length===2&&pm.pair_compare.files.every(x=>x.status==="added"&&[I.source.path,I.audit.path].includes(x.filename)));
  add("documents exactly22 additions",pm.docs.files.length===22&&pm.docs.files.every(x=>x.status==="added"&&!x.path.includes("/sources/")));
  add("final only receipt addition",pm.final_compare.files.length===1&&pm.final_compare.files[0].status==="added"&&pm.final_compare.files[0].filename===I.documents["PUBLICATION_READBACK.json"].path);
  for(let n=0;n<pm.pair_path_chain.length;n++){
    const x=pm.pair_path_chain[n];
    add("actual Git source path level "+n,x.requested_sha===x.actual_sha&&x.complete_metadata_read===true&&(n===0?x.actual_sha===pm.pair.tree:pm.pair_path_chain[n-1].selected_entry.sha===x.actual_sha));
  }
  const leaves=pm.pair_path_chain.at(-1).leaf_entries;
  add("actual source/audit leaf blobs",leaves.length===2&&[I.source,I.audit].every(r=>leaves.some(x=>x.path===r.path.split("/").at(-1)&&x.sha===r.git_blob&&x.size===r.bytes&&x.type==="blob")));
  add("Contents error and exact Git recovery remain explicit",I.read_qualification.source_contents_error.status==="rejected"&&I.read_qualification.note.includes("404")&&I.read_qualification.candidate_file_versions_read===25&&I.read_qualification.provider_file_versions_read===11);
  return {schema:"p196-three-six-fourteen-independent-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
    module,endpoints:[ep],raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:araw},full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:araw.trim()},explicit_argument_counts:{[ep]:9},argument_order:{[ep]:args},direct_imports:api.direct_imports};
}
