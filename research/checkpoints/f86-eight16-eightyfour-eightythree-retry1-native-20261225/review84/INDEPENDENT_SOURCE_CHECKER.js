function reviewEightyFourSource(I, H) {
  const checks=[];
  function check(id, pass, evidence) { checks.push({id,passed:Boolean(pass),evidence}); }
  function pin(t) { return H.textPin(t); }
  function same(id,a,b) {check(id,a===b,{left:pin(a),right:pin(b)});}
  function declaration(s,name) {
    const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"(?=\\s|\\()","m").exec(s);
    if(!m)throw Error("Missing declaration "+name);
    const t=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def|instance) |\/--|#print|end )/.exec(t);
    return(n?t.slice(0,n.index):t).trimEnd();
  }
  function typeOf(s,name) {
    const p=s.indexOf("theorem "+name)+"theorem ".length+name.length;
    if(p<name.length+"theorem ".length)throw Error("Missing public theorem");
    const e=s.indexOf(" := by",p); if(e<0)throw Error("Missing proof separator");return s.slice(p,e);
  }
  function tuples(s,name) {
    const d=declaration(s,name), rhs=d.slice(d.indexOf(":=")+2);
    const groupRe=/w = (\d+) ∧ q = (\d+) ∧/g,groups=[...rhs.matchAll(groupRe)];
    return groups.flatMap((g,i)=>{
      const body=rhs.slice(g.index+g[0].length,i+1<groups.length?groups[i+1].index:rhs.length);
      return [...body.matchAll(/z = (\d+) ∧ s = (\d+)/g)].map(m=>[+g[1],+g[2],+m[1],+m[2]]);
    });
  }
  const s=I.source, a=I.audit, old=I.baseline_source,oa=I.baseline_audit;
  const ep="actual196_0001000_ten_eight_four_nine_sixteen_eighty_four";
  const oldep="actual196_0001000_ten_eight_four_nine_sixteen_eighty_five";
  check("source_exact_frozen_hash",pin(s).sha256==="624ac0cf92098ac57664d01e7c3c6d2f0939a7f982abf276573482ad0858827a",pin(s));
  check("source_exact_frozen_length",pin(s).bytes===32049,pin(s).bytes);
  check("source_exact_frozen_git",pin(s).git_blob_sha1==="4f616fecb5552591d04c6f9ea7e48dc5a260479f",pin(s).git_blob_sha1);
  check("audit_exact_frozen_hash",pin(a).sha256==="0e219c6d0bf5938801c33141928ce07db75d8c4c84ea0e70152a531667f61f87",pin(a));
  check("audit_exact_frozen_length",pin(a).bytes===13215,pin(a).bytes);
  check("audit_exact_frozen_git",pin(a).git_blob_sha1==="36af9bf9a273cf169673ccaf2414681e4ce24a3e",pin(a).git_blob_sha1);
  check("baseline_genuine_root_pass",I.prior_review.schema===1&&I.prior_review.status==="PASS_UNCOMPILED",{schema:I.prior_review.schema,status:I.prior_review.status});
  check("baseline_author_role_disclosed",I.prior_review.reviewer.source_author==="/root/audit_existing",I.prior_review.reviewer);
  check("baseline_source_bound",I.prior_review.source.sha256===pin(old).sha256&&I.prior_review.source.bytes===pin(old).bytes,I.prior_review.source);
  check("baseline_audit_bound",I.prior_review.audit.sha256===pin(oa).sha256&&I.prior_review.audit.bytes===pin(oa).bytes,I.prior_review.audit);
  check("baseline_current_carrier_bound",I.prior_review.candidate.exact_identity_carrier==="0f8b4280d4272a4eb48eb3917ed9883f24f0de3a",I.prior_review.candidate);
  const st=typeOf(s,ep),ot=typeOf(old,oldep),tel=st.split(" :\n")[0];
  const insertion="\n    (columnSum d L 10 = 18 → Q (columnSum d L) L 10 ≠ 14) ∧";
  const expected=ot.replaceAll("SixteenEleventhEightyFiveSupport","SixteenEleventhEightyFourSupport").replace("\n    SixteenEleventhCarrySupport",insertion+"\n    SixteenEleventhCarrySupport");
  same("whole_public_type_only_support_rename_and_new_consequence",st,expected);
  same("original_public_telescope",tel,I.prior_review.public_telescope);
  const binders=[...tel.matchAll(/\(([A-Za-z_][A-Za-z_0-9]*) : /g)].map(x=>x[1]);
  check("exact17_binder_names",JSON.stringify(binders)===JSON.stringify(["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]),binders);
  check("exact14_original_premises",binders.filter(x=>!["t","d","L"].includes(x)).length===14,binders);
  const firstImp=st.slice(st.indexOf(" :\n")+3,st.indexOf("17 ≤ L"));
  same("five_conditional_branch_hypotheses",firstImp,ot.slice(ot.indexOf(" :\n")+3,ot.indexOf("17 ≤ L")));
  check("five_implication_arrows",(firstImp.match(/→/g)||[]).length===5,firstImp);
  same("complete_same_ancestor_tail",st.slice(st.indexOf("(∃ (a p")),ot.slice(ot.indexOf("(∃ (a p")));
  same("source_options",s.split("\n").filter(x=>x.startsWith("set_option ")).join("\n"),old.split("\n").filter(x=>x.startsWith("set_option ")).join("\n"));
  check("only_one_public_endpoint",(s.match(/^theorem /gm)||[]).length===1,(s.match(/^theorem /gm)||[]).length);
  check("only_new85_dependency_import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport",s.split("\n")[0]);
  check("no_added_proof_bypass",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s),{scanned:"complete current source"});
  check("no_model_or_finite_range_evaluator",!/\b(?:List\.range|Fin\.forall_fin_succ|native_decide)\b/.test(s),{scanned:"complete current source"});
  const ns=tuples(s,"SixteenEleventhEightyFourSupport"),os=tuples(old,"SixteenEleventhEightyFiveSupport");
  check("84_declared_literal_tuples",ns.length===84,ns.length);
  check("85_baseline_literal_tuples",os.length===85,os.length);
  check("84_unique_literals",new Set(ns.map(JSON.stringify)).size===84,new Set(ns.map(JSON.stringify)).size);
  const removed=os.filter(x=>!ns.some(y=>JSON.stringify(x)===JSON.stringify(y))),added=ns.filter(x=>!os.some(y=>JSON.stringify(x)===JSON.stringify(y)));
  check("only_removed_tuple",JSON.stringify(removed)==="[[18,16,9,14]]",removed);
  check("no_added_tuple",added.length===0,added);
  same("ordered_subset_complete",JSON.stringify(ns),JSON.stringify(os.filter(x=>JSON.stringify(x)!=="[18,16,9,14]")));
  ns.forEach((x,i)=>check("retained_literal_"+String(i+1).padStart(2,"0"),os.some(y=>JSON.stringify(x)===JSON.stringify(y)),x));
  const currentDefs=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  const oldDefs=[...old.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  const common=currentDefs.filter(x=>oldDefs.includes(x));
  check("nineteen_complete_copied_helpers",common.length===19,common);
  const copied=common.map(name=>{const n=declaration(s,name),o=declaration(old,name);same("copied_complete_private_"+name,n,o);return{name,current:pin(n),prior:pin(o)};});
  const removal=" ∨\n      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 14)";
  const p=oa.indexOf("((columnSum d L 10) = 18 ∧ (Q (columnSum d L) L 9) = 16 ∧");
  const q=oa.indexOf("\n    (Q (columnSum d L) L 9 = 16 →",p);
  check("audit_qualified_final_group",p>=0&&q>p,{start:p,end:q});
  const group=oa.slice(p,q);check("one_removed_audit_clause",group.split(removal).length===2,{occurrences:group.split(removal).length-1});
  const changed=oa.slice(0,p)+group.replace(removal,"")+oa.slice(q);
  const ea=changed.replaceAll("EightyFive","EightyFour").replaceAll("eighty_five","eighty_four").replace("\n    ((((columnSum d L 10) = 9",insertion+"\n    ((((columnSum d L 10) = 9");
  same("whole_literal_audit_exact_baseline_delta",a,ea);
  let inverse=a.replaceAll("EightyFour","EightyFive").replaceAll("eighty_four","eighty_five").replace(insertion,"");
  const newFinalEnd="      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 12))))";
  const oldFinalEnd="      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 12)"+removal+")))";
  check("unique_audit_inverse_location",inverse.split(newFinalEnd).length===2,{occurrences:inverse.split(newFinalEnd).length-1});
  inverse=inverse.replace(newFinalEnd,oldFinalEnd);
  same("whole_literal_audit_inverse",inverse,oa);
  const as=a.indexOf("\n",a.indexOf("example")),ae=a.indexOf(" := by",as),at=a.slice(as,ae);
  same("audit_telescope_original",at.split(" :\n")[0],tel);
  check("audit_full_correct_endpoint",a.includes("exact P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport."+ep),ep);
  check("audit_no_named_support_predicates",!/(?:SixteenTenthSupport|SixteenIncomingEleventhSupport|SixteenEleventhEightyFourSupport|SixteenEleventhCarrySupport)\s/.test(at),{literal_type:pin(at)});
  check("audit_same_exact17_argument_application",a.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"),binders);
  const apiRows=[];
  for(const h of I.prior_apis.headers) {
    const text=I.reference_files[h.source];if(typeof text!=="string")throw Error("Missing API body "+h.source);
    const actual=pin(text),idx=text.indexOf(h.exact_header);
    check("api_source_hash_"+h.name,actual.sha256===h.source_pin.sha256&&actual.bytes===h.source_pin.bytes,{actual,expected:h.source_pin});
    check("api_exact_header_"+h.name,idx>=0&&text.split(h.exact_header).length===2,{source:h.source,header:h.exact_header});
    if(h.start_utf8_byte!==undefined)check("api_declared_byte_offset_"+h.name,idx>=0&&H.utf8(text.slice(0,idx)).length===h.start_utf8_byte,{declared:h.start_utf8_byte,actual:idx<0?null:H.utf8(text.slice(0,idx)).length});
    apiRows.push({name:h.name,source:h.source,source_pin:actual,header:h.exact_header,start_utf8_byte:idx<0?null:H.utf8(text.slice(0,idx)).length});
  }
  const carrySource=I.reference_files["prior87/draft/OuterElevenTenEightFourNineSixteenEleventh.lean.txt"];
  const carryDef=declaration(carrySource,"SixteenEleventhCarrySupport");
  check("prior_fifth_carry_implication_is_actual",carryDef.includes("((w = 18 ∧ s = 14) →\n    z = 9 ∧ u = 1 ∧ v = 0 ∧ r = 0 ∧\n    a = 1 ∧ b = 0 ∧ c = 1 ∧ q11 = 4 ∧ qh11 = 0)"),carryDef);
  check("wrapper_extracts_fifth_clause_same_Q",s.includes("obtain ⟨_,_,_,_,_,_,_,hQeleven,hBack⟩ := hCuts.2.2.2.2 ⟨hw,hs⟩"),{source_declaration:ep});
  check("same_history_saved_before_destructuring",s.includes("have hHistorySaved := hHistory\n  obtain ⟨_a,p,_V,W,_ha,hp,_hRest⟩ := hHistory"),{source_declaration:ep});
  check("same_selected_p_used_for_Q2",s.includes("hpal hQone p W hp"),{source_declaration:ep});
  check("original_all_four_carry_premises_for_future",s.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"),{source_declaration:ep});
  check("no_branch_assumed_before_implications",st.indexOf("columnSum d L 10 = 18")>st.indexOf("SixteenEleventhEightyFourSupport"),{type:pin(st)});
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_DATA":"FAIL_DATA",checks,check_count:checks.length,failed:checks.filter(x=>!x.passed),copied,api_bindings:apiRows,tuples:ns,removed,added,source_type:st,literal_type:at,telescope:tel,definitions:currentDefs,scope:{accepted:43,pending_prerequisites:3,new_modules:1,endpoints:1},execution:{Lean:0,model:0,controller:0,helper:0,original_provider:0,ref:0},method:"Exact text, type, source identity and declared-literal parsing only; no numerical model or Lean proof evaluated."};
}
