// Author text, hash, API and constructor checks only. No Lean or mathematical search execution.
function validateHeadFourSource(files, pins, H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>({sha256:H.sha256(t),bytes:H.utf8(t).length,git_blob:H.gitBlobOfText(t,H.utf8)});
 const src=files["RootEightPhaseFortyThreeFiveZeroHeadFour.lean"];
 const APIs=JSON.parse(files["api_contracts.json"]),headers=JSON.parse(files["complete_headers.json"]);
 const definitions=JSON.parse(files["complete_definitions.json"]),registry=JSON.parse(files["registry.json"]);
 const deps=JSON.parse(files["dependency_bindings.json"]),macros=JSON.parse(files["private_macro_contracts.json"]);
 const constructor=JSON.parse(files["constructor_correspondence.json"]);
 const core=JSON.parse(files["authority/accepted583_core.json"]);
 for(const r of pins){const p=pin(files[r.path]);ck("input "+r.path,p.sha256===r.sha256&&p.bytes===r.bytes&&p.git_blob===r.git_blob);}
 ck("current source pin",eq(pin(src),{sha256:"93f619cf286e6833cf33a36c99f33d0d678da6081d31e897a1e448b81f9e5744",bytes:14401,git_blob:"5b4bcbd3bab54d243c8755546b925f26886346f7"}));
 ck("two accepted direct P196 imports",eq(Array.from(src.matchAll(/^import (P196\.\S+)$/gm),m=>m[1]),deps.direct_p196_imports.map(x=>x.module)));
 ck("explicit PrivateName import",src.includes("import Lean.PrivateName"));
 ck("direct Root original identity numbers",eq(deps.direct_p196_imports.map(x=>x.accepted_number),[595,598]));
 for(const r of deps.direct_p196_imports){
  const support=deps.support_sources.find(x=>x.module===r.module);
  ck("same accepted direct source "+r.module,support.sha256===r.source_sha256 && /^[a-f0-9]{64}$/.test(r.object_sha256)&&/^[a-f0-9]{64}$/.test(r.receipt_sha256));
 }
 ck("no reconstructed current catalog",deps.current_core_not_reconstructed===true&&deps.current_root_reported_count===598);
 ck("historical583 authority exact",core.accepted_count===583&&core.pairs.length===583&&pin(files["authority/accepted583_core.json"]).sha256==="71b11dca5d7968a27d092aa8cd5ab9d004a94555f30573c626f36d5bbf5416ed");
 ck("sixteen complete supplier texts",deps.support_sources.length===16);
 for(const r of deps.support_sources){
  const p=pin(files[r.path]);
  ck("supplier pin "+r.module,p.sha256===r.sha256&&p.bytes===r.bytes&&p.git_blob===r.git_blob);
  if(r.accepted_tuple)ck("historical accepted tuple "+r.module,eq(core.pairs[r.core583_index],r.accepted_tuple)&&r.accepted_tuple.source_sha256===p.sha256);
  if(r.accepted_original)ck("published original "+r.module,r.accepted_original.source_sha256===p.sha256&&r.accepted_original.original_steps.every(x=>x.exit_code===0));
 }
 ck("thirty-three complete supplier contracts",APIs.length===33);
 for(const a of APIs){
  const r=deps.support_sources.find(x=>x.module===a.module);
  ck("full API "+a.name,files[r.path].includes(a.text)&&H.sha256(a.text)===a.sha256&&r.sha256===a.source_sha256&&r.git_blob===a.source_git_blob);
 }
 ck("eight complete headers",headers.length===8&&(src.match(/^(?:private )?theorem /gm)||[]).length===8);
 for(const h of headers)ck("header "+h.name,src.includes(h.header)&&h.header.endsWith(":="));
 ck("four public endpoints",registry.endpoints.length===4&&headers.filter(x=>!x.private).length===4);
 ck("registry current source",registry.source.sha256===pin(src).sha256&&registry.source.bytes===pin(src).bytes&&registry.source.git_blob===pin(src).git_blob);
 ck("exact endpoint audit list",eq(Array.from(src.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),registry.endpoints.map(x=>x.name.split(".").pop())));
 for(const d of definitions)ck("complete definition "+d.name,src.includes(d.text));
 ck("four new private aliases",macros.current.length===4);
 for(const m of macros.current){
  const target=deps.support_sources.find(x=>x.module===m.target_module);
  ck("private alias "+m.name,src.includes(m.text)&&m.text.includes(m.target_module)&&m.text.includes(m.target_name));
  ck("full private target "+m.target_name,files[target.path].includes(m.target_header)&&target.sha256===m.target_source_sha256);
 }
 const reverse=macros.adopted_reverse_digits_alias;
 const reverseSource=deps.support_sources.find(x=>x.module===reverse.module);
 const reverseTarget=deps.support_sources.find(x=>x.module===reverse.target.module);
 ck("adopted actual reverse-digits macro",files[reverseSource.path].includes(reverse.text)&&reverseSource.sha256===reverse.source_sha256);
 ck("adopted actual reverse-digits target",files[reverseTarget.path].includes(reverse.target.text)&&reverseTarget.sha256===reverse.target.source_sha256);
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck("fixed option "+option,src.split("\n").includes(option));
 ck("no forbidden proof placeholder",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(src)&&!/^axiom\s/m.test(src));
 ck("bounded namespace present",src.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
 ck("full five-witness thirty-field producer",constructor.witnesses.length===5&&constructor.entries.length===30&&constructor.full_prior_words_retained_as==="hwordsSaved");
 const words=APIs.find(x=>x.name==="FiveZeroRefinedWords").text;
 ck("entire old producer definition bound",constructor.parent_words_header===words);
 for(const e of constructor.entries)ck("old actual field "+e.position,words.includes(e.type_text));
 for(const fragment of [
 "have hwordsSaved := hwords",
 "hprior.2.2.2.2.2.2 hk5 hnext0",
 "have hWactual : (Q 45).tail.tail=W",
 "simp only [h45,hUword,List.tail_cons]",
 "FiveZeroRefinedTrace Q ∧",
 "FiveZeroRefinedWords Q ∧",
 "SecondNineContinuationTrace Q ∧ FiveZeroHeadFourTrace Q",
 "(hrow12 : Q 12=P++[2])",
 "(h9 : (Q 33).tail.headD 0=9)",
 "ht.1.2.1.2.2.1 ht.2.2.2.2.1",
 "hW hV hb47 hb48 hWr hAword h48 hmap48 h494 h48guard",
 "have h48guard := (returning_phase48_eleven_nine_exclusion Q h).2.2",
 "hinput9.trans (phase47_nine_aligned_prefix T htail9)",
 "exact hguard hports.2 hsecond9",
 "List.zipWith (·+·) (digits G 0++[4+exitCarry G 0])",
 "((8+exitCarry G.reverse 1)::(digits G.reverse 1).reverse)",
 "let t := exitCarry R.reverse 1",
 "let g := 2*w+t",
 "let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 1",
 "(g+exitCarry H.reverse 1)/10",
 "have hz : (1:Nat)=0",
 "have hz : (0:Nat)=15",
 "have hz : (0:Nat)=4",
 "W.headD 0=0 ∧ exitCarry W.tail.reverse 1=0",
 "A.tail.headD 0=8 ∧ exitCarry A.tail.reverse 1=0 ∧ D.headD 0=11"
 ])ck("actual word/port "+fragment,src.includes(fragment));
 ck("physical producer has no new omega closure",!src.slice(src.indexOf("theorem returning_phase39_five_six_phase49_four_following_zero")).includes("omega"));
 const delta=JSON.parse(files["history/outer_cons_transport_delta.json"]),old=files["history/unexecuted_draft115081.lean.txt"];
 ck("unexecuted draft exact",pin(old).sha256===delta.before.sha256&&pin(old).bytes===delta.before.bytes&&pin(old).git_blob===delta.before.git_blob);
 ck("single exact preventive inverse",src.split(delta.after_text).length===2&&src.replace(delta.after_text,delta.before_text)===old&&delta.inverse_exact===true);
 for(const h of headers)ck("preflight header unchanged "+h.name,old.includes(h.header));
 ck("no invented observed failure",delta.observed_compiler_failure===false&&delta.native_calls===0);
 const peer=JSON.parse(files["adopted_reviews/phase48_source_env_review.json"]);
 ck("exact full guard peer adopted",peer.subject.source_sha256===deps.direct_p196_imports[1].source_sha256&&peer.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
 ck("source peer distinct from native authority",peer.native_status==="SOURCE_UNCHANGED_OWN_NATIVE_PENDING_ROOT_SOLE_OWNER"&&deps.direct_p196_imports[1].accepted_number===598);
 return {schema:"p196-author-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,
  failed:checks.filter(x=>!x.pass),checks,execution_context:"CLOUD_V8_TEXT_ONLY",
  native_process_calls:0,compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,archive_reads:0,scalar_enumeration_calls:0,ref_mutations:0};
}
