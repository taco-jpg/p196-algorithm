function reviewThirteenEighteen(I,H){
const checks=[],ck=(id,p,detail)=>checks.push({id,pass:!!p,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const r=I.records,s=r.source.content,a=r.audit.content,d=JSON.parse(r.donors.content),api=JSON.parse(r.api.content),prior=JSON.parse(r.prior_review.content),old=r.reviewed_donor_source.content,P="02bcc8c3006c8d0af1b7253180f2d27cf3cf23fb",M="P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction";
for(const [n,z]of Object.entries(r))ck("input_pin."+n,pin(z.content,z.pin));
ck("paired_origins",I.reviewed_commit===P&&r.source.commit===P&&r.audit.commit===P);
ck("current_source_api_pin",pin(s,api.source));ck("current_audit_api_pin",pin(a,api.audit));
ck("genuine_reviewed_donor",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit==="2d95ddf4f6ce05a52414ec4e890de29e79a218ed"&&prior.checks_failed===0&&prior.blockers.length===0&&prior.native_acceptance===false);
ck("donor_source_genuine_binding",r.reviewed_donor_source.commit===prior.source.commit&&r.reviewed_donor_source.path===prior.source.path&&pin(old,prior.source));
function declaration(t,name){const all=Array.from(t.matchAll(/^(?:private )?(?:def|theorem) (\w+)\b/gm)),i=all.findIndex(m=>m[1]===name);if(i<0)return null;let end=i+1<all.length?all[i+1].index:t.indexOf("\n#print",all[i].index);if(end<0)end=t.length;let z=t.slice(all[i].index,end);const doc=z.indexOf("\n/--");if(doc>=0)z=z.slice(0,doc);return z.trimEnd()+"\n";}
const donorNames=["NgCell","ng_cell","same_canonical_columns","growing_outer_at_most_ten","ng_0_1_eighteen_impossible"];
ck("five_exact_declared_donors",eq(Object.keys(d.declarations),donorNames));
for(const name of donorNames){const v=d.declarations[name];ck("donor_current."+name,declaration(s,name)===v.body);ck("donor_prior."+name,declaration(old,name)===v.body);ck("donor_body_pin."+name,pin(v.body,v));}
const adapt=d.predecessor_adaptation;ck("adapter_origin_exact",adapt.original===declaration(old,"actual_predecessor"));ck("adapter_current_exact",adapt.new===declaration(s,"actual_predecessor_three"));
ck("adapter_four_exact_substitutions",eq(adapt.changes,[["actual_predecessor","actual_predecessor_three"],["(hW : 5 ≤ W)","(hW : 3 ≤ W)"],["∧ 4 ≤ L ∧","∧ 2 ≤ L ∧"],["have hL : 4 ≤ L","have hL : 2 ≤ L"]]));
let x=adapt.original;for(let i=0;i<adapt.changes.length;i++){const [before,after]=adapt.changes[i];ck("adapter_forward_occurrence."+i,x.split(before).length-1===1);x=x.replace(before,after);}ck("adapter_forward_full",x===adapt.new);
for(let i=adapt.changes.length-1;i>=0;i--){const [before,after]=adapt.changes[i];ck("adapter_inverse_occurrence."+i,x.split(after).length-1===1);x=x.replace(after,before);}ck("adapter_inverse_full",x===adapt.original);
const names=Array.from(s.matchAll(/^(?:private )?(?:def|theorem) (\w+)\b/gm),m=>m[1]);ck("exact_nine_declarations",eq(names,["NgCell","ng_cell","same_canonical_columns","actual_predecessor_three","growing_outer_at_most_ten","ng_0_1_eighteen_impossible","ng_0_0_thirteen","admissible_output_cannot_start_thirteen_eighteen","actual196_thirteen_eighteen_prefix_impossible"]));
const dirs=(t,k)=>Array.from(t.matchAll(new RegExp("^"+k+" (.+)$","gm")),m=>m[1]);
ck("Foundation_only",eq(dirs(s,"import"),["P196.Foundations.LychrelDigitSums"]));
ck("audit_single_module_import",eq(dirs(a,"import"),[M]));
ck("namespace",eq(dirs(s,"namespace"),[M])&&eq(dirs(s,"end"),[M]));
ck("resource_options",eq(dirs(s,"set_option"),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
ck("no_holes_or_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|run_tac|implemented_by)\b/.test(s+"\n"+a));
ck("no_linter_escape",!/set_option\s+(?:linter|warningAsError)/.test(s+"\n"+a));
const pm=Array.from(s.matchAll(/^theorem (\w+)\b/gm)),am=Array.from(a.matchAll(/^example\b/gm)),endpoints=pm.map(m=>M+"."+m[1]),types=[];
ck("two_full_ordered_publics",pm.length===2&&am.length===2&&eq(endpoints,api.endpoints)&&api.explicit_imported_types===2);
for(let i=0;i<pm.length;i++){const m=pm[i],n=am[i],fqn=endpoints[i],rs=s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)),ra=a.slice(n.index+n[0].length,a.indexOf(":=",n.index+n[0].length)),full=rs.trim(),fa=ra.trim(),head=full.slice(0,full.lastIndexOf(" : False")),args=Array.from(head.matchAll(/\(([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*)\s*:/g),z=>z[1].split(/\s+/)).flat();ck("full_audit_type."+fqn,full===fa&&full===api.full_public_types[fqn]&&fa===api.full_expanded_types[fqn]);ck("raw_audit_type."+fqn,rs===ra);ck("caller_order."+fqn,eq(args,api.caller_arguments[fqn])&&args.length===[6,8][i]);const start=a.indexOf(":=",n.index+n[0].length)+2,end=i+1<am.length?am[i+1].index:a.indexOf("#print",start),application=a.slice(start,end).trim().replace(/\s+/g," ");ck("audit_application."+fqn,application===fqn+" "+args.join(" "));types.push({fqn,raw_source:rs,raw_audit:ra,full_source:full,full_audit:fa,raw_equal:rs===ra,arguments:args,audit_application:application,pin:H(full)});}
const sc=Array.from(s.matchAll(/^#print axioms (.+)$/gm)),ac=Array.from(a.matchAll(/^#print axioms (.+)$/gm));
ck("source_FQN_commands",eq(sc.map(x=>x[1]),endpoints));ck("audit_FQN_commands",eq(ac.map(x=>x[1]),endpoints));ck("source_commands_inside_namespace",sc.every(x=>x.index>s.indexOf("namespace "+M)&&x.index<s.lastIndexOf("end "+M)));
const h13=declaration(s,"ng_0_0_thirteen"),generic=declaration(s,"admissible_output_cannot_start_thirteen_eighteen"),actual=declaration(s,"actual196_thirteen_eighteen_prefix_impossible");
ck("head_scalar_exact_predicate",h13.includes("(h : NgCell x 0 0 13 a b)")&&h13.includes("x = 6 ∧ a = 0 ∧ b = 1")&&h13.includes("rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩"));
ck("generic_width_two",types[0].full_source.includes("(hL : 2 ≤ L)"));
ck("generic_growth_case_complete",generic.includes("by_cases hz : carry p L = 0")&&generic.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)")&&generic.includes("growing_outer_at_most_ten p L ha hg"));
ck("same_head_zero_cuts",generic.includes("ng_cell p L 0 0 0 13 ha (by omega) hng hl0\n      (by simpa only [Nat.sub_zero] using hng) h0"));
ck("same_second_actual_cuts",generic.includes("ng_cell p L 1 0 1 18 ha (by omega) hng hl1 hh1 h1"));
ck("second_reused_impossibility",generic.includes("exact ng_0_1_eighteen_impossible _ _ _"));
ck("actual_positive_time",types[1].full_source.includes("(hk : 0 < k)"));
ck("actual_target_width_three",types[1].full_source.includes("(hW : 3 ≤ W)"));
ck("adapter_predecessor_width_two",adapt.new.includes("have hL : 2 ≤ L := by omega")&&adapt.new.includes("nextWidth (columnSum a L) L ≤ L+1"));
ck("adapter_canonical_value_attachment",adapt.new.includes("canonical_exists (orbit 196 k)")&&adapt.new.includes("DecimalDigits.orbit_positive 196 (by decide) k")&&adapt.new.includes("representation_next (orbit 196 k) a (columnSum a L) L hprev"));
ck("adapter_same_width_unique",adapt.new.includes("DecimalQuantitativeMass.decimalLength_of_canonical")&&adapt.new.includes("same_canonical_columns (step (orbit 196 k)) d f"));
ck("adapter_all_column_join",adapt.new.includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i")&&adapt.new.includes("exact (hcols i hi).symm.trans heq.symm"));
ck("actual_wrapper_same_predecessor",actual.includes("actual_predecessor_three k W d hk hcanon hW")&&actual.includes("(columnSum a L) L ha hL\n    ((hcols 0 (by omega)).trans h0)\n    ((hcols 1 (by omega)).trans h1)"));
ck("no_FourEleven_dependency",!s.includes("import P196.Actual196NongrowthAdjacency.FourEleven"));
const sd=JSON.parse(r.scalar_diagnostic.content);
ck("author_scalar_result_preserved",sd.result.checked===76&&sd.result.matches===1&&sd.result.failures.length===0&&sd.result.status==="PASS"&&sd.executions===1&&typeof sd.program==="string");
ck("no_scalar_census_reexecution",I.scalar_census_executions_by_reviewer===0);
ck("native_pending",api.native_acceptance===false&&JSON.parse(r.author_checks.content).native_acceptance===false&&sd.result.native_acceptance===false);
return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,types,exact_reused_declarations:donorNames,adaptation_changes:adapt.changes,new_scalar_census_executions:0,author_scalar_result:{checked:76,matches:1,failures:[],attributed:true,reexecuted:false},native_acceptance:false,operations:{lean:0,python:0,native:0,original_endpoints:0,binary_reads:0,validators:0,scalar_census_reruns:0,source_edits:0,gate_changes:0,ref_mutations:0}};
}

// Call reviewThirteenEighteen(input, H) with the authenticated hash support in VERIFIER_INPUT_MANIFEST.json.
// The saved author scalar program is read as text; this verifier never executes it.
