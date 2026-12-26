// Independent immutable source/API review. No Lean or original-byte operation.
function block(text,name){const m=[...text.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].find(x=>x[1]===name);if(!m)return null;const tail=text.slice(m.index),next=tail.slice(1).search(/^(?:private (?:theorem|def)|theorem|#print|end)\b/m);let body=next<0?tail:tail.slice(0,next+1);const doc=body.indexOf("\n/--");if(doc>=0)body=body.slice(0,doc);return body.trimEnd();}

function reviewSelected(I,H,block){
const C=[],ck=(id,v,detail)=>C.push({id,pass:!!v,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const R=I.records;for(const [k,r]of Object.entries(R))ck("input."+k,pin(r.content,r.pin));
const s=R.source.content,a=R.audit.content,b=R.baseline_source.content,ba=R.baseline_audit.content,d=JSON.parse(R.delta.content),api=JSON.parse(R.api.content),deps=JSON.parse(R.dependencies.content),prior=JSON.parse(R.prior_review.content);
const M="P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile",names=["actual196_ten_twelve_eleven_nine_first_incoming_profile","actual196_ten_twelve_eleven_nine_two_predecessor_profile","actual196_ten_twelve_eleven_nine_selected_two_predecessor_profile"],eps=names.map(n=>M+"."+n);
ck("baseline.genuine",prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit===d.baseline.commit&&prior.checks_failed===0&&prior.blockers.length===0&&pin(R.prior_review.content,d.baseline.genuine_review));
ck("baseline.source_audit",pin(b,d.baseline.source)&&pin(ba,d.baseline.audit)&&pin(b,prior.source)&&pin(ba,prior.audit));
ck("current.paired",R.source.commit===I.reviewed_commit&&R.audit.commit===I.reviewed_commit&&d.current.commit===I.reviewed_commit&&pin(s,d.current.source)&&pin(a,d.current.audit));
ck("three.imports",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
ck("audit.import",eq(a.match(/^import .+$/gm),["import "+M]));ck("options.unchanged",eq(s.match(/^set_option .+$/gm),b.match(/^set_option .+$/gm)));
const clean=(s+"\n"+a).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("no_holes_axioms_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
ck("no_unsupported_escape",!/\b(by_contra|run_tac|elab|macro|syntax)\b|#eval|linter\./.test(clean));
ck("exact_public_inventory",eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
ck("67.private_inventory",[...s.matchAll(/^private (?:theorem|def) /gm)].length===67);
ck("namespace",s.includes("namespace "+M+"\n")&&s.trimEnd().endsWith("end "+M));
ck("source.axiom_commands",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),eps)&&eps.every(f=>s.indexOf("#print axioms "+f)<s.lastIndexOf("end "+M)));
ck("audit.axiom_commands",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),eps));
const examples=[...a.matchAll(/^example\b/gm)];ck("three.full_audits",examples.length===3);
const types=[];
for(let i=0;i<3;i++){
const n=names[i],f=eps[i],p=s.indexOf("theorem "+n)+8+n.length,q=examples[i].index+7,raw=s.slice(p,s.indexOf(":=",p)),araw=a.slice(q,a.indexOf(":=",q)),type=raw.trim(),expanded=araw.trim(),args=[];let k=0;
while(k<type.length){while(k<type.length&&/\s/.test(type[k]))k++;if(type[k]!=="(")break;let depth=0,e=k;for(;e<type.length;e++){if(type[e]==="(")depth++;if(type[e]===")"&&--depth===0)break;}const v=type.slice(k+1,e);args.push(...v.slice(0,v.indexOf(":")).trim().split(/\s+/));k=e+1;}
ck("full_type."+n,type===expanded&&api.full_public_types[f]===type&&api.full_expanded_types[f]===expanded&&pin(type,api.type_pins[f]));
ck("ten_callers."+n,eq(args,["k","W","d","hk","hc","hW","h0","h1","h2","h3"]));
ck("audit_application."+n,new RegExp(f.replaceAll(".","\\.")+"\\s+k W d hk hc hW h0 h1 h2 h3").test(a));
ck("actual_same_canonical_width."+n,type.includes("(hc : Canonical (orbit 196 k) d W)")&&type.includes("(hW : 5 ≤ W)"));
if(i<2)ck("old_full_type."+n,type===prior.full_public_types[f]&&expanded===prior.full_expanded_types[f]);
types.push({fqn:f,raw_source:raw,raw_audit:araw,full_source:type,full_audit:expanded,raw_equal:raw===araw,pin:H(type),arguments:args});
}
ck("guards.0_4_5",types[0].full_source.includes("(hk : 0 < k)")&&types[1].full_source.includes("(hk : 4 ≤ k)")&&types[2].full_source.includes("(hk : 5 ≤ k)"));
ck("API.paired_roles",api.source.commit===I.reviewed_commit&&api.audit.commit===I.reviewed_commit&&pin(s,api.source)&&pin(a,api.audit));
let x=b;for(const p of d.source_patches){ck("forward.unique."+p.id,x.split(p.before).length===2);x=x.replace(p.before,p.after);}ck("four.patch_full_forward",d.source_patches.length===4&&x===s);
for(const p of [...d.source_patches].reverse()){ck("inverse.unique."+p.id,x.split(p.after).length===2);x=x.replace(p.after,p.before);}ck("full_inverse",x===b);ck("audit.exact_append",ba+d.audit_append===a&&a.slice(0,ba.length)===ba);
const oldNames=[...b.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]),newNames=[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]);
ck("46.old_24.new",oldNames.length===46&&newNames.length===70&&newNames.filter(n=>!oldNames.includes(n)).length===24);
for(const n of oldNames)ck("old_declaration."+n,block(b,n)===block(s,n));

const gb=block(s,"growing_three_second_scalar"),ga=block(s,"growing_three_affine_selects_bits"),ab=block(s,"actual_fourteen_affine_bits"),wb=block(s,"fourteen_affine_width_at_least_five"),pub=block(s,names[2]);
ck("high_first_cut_retained",gb.includes("x = 7+2*b+9*h ∧ a = h ∧ b ≤ h")&&ga.includes("have hhi1 : carry p (L-1) = 1 := by omega")&&ga.indexOf("have hhi1")>ga.indexOf("have hb1"));
ck("both_bzero_high_cases",block(s,"growing_three_third_bzero_scalar").includes("rcases hh' with rfl | rfl")&&ga.includes("by_cases hb0 : b = 0")&&ga.includes("growing_three_third_bzero_scalar"));
ck("bone_delay_fourth",ga.includes("growing_three_third_bone_scalar")&&ga.includes("10+5*c+3*e")&&ga.includes("exact ⟨hb1, by omega, by omega⟩"));
ck("growth_outer_uses_low_transition",block(s,"growing_outer_at_most_ten").includes("(folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1")&&block(s,"growing_outer_at_most_ten").includes("next_column_overflow_outer p L ha.1 hg"));
ck("two_exact_actual_ng_pulls",(ab.match(/actual_nongrowing_pullback/g)||[]).length===2&&ab.includes("actual_nongrowing_pullback (k-1) W s")&&ab.includes("actual_predecessor ((k-1)-1) W t"));
ck("same_canonical_global_application",ab.includes("(((k-1)-1)-1) u L hcu huHead")&&ab.includes("have hbound := hactual.1")&&ab.includes("nongrowing_three_large_second"));
ck("R_time3_guard",ab.includes("(hk : 3 ≤ k)")&&ab.includes("(hW : 5 ≤ W)"));
ck("reflection_width_no_new_premise",wb.includes("columnSum_symmetric d L 1")&&wb.includes("L-1-1 = 2")&&wb.includes("rw [hind, h1, h2] at hsym")&&!wb.includes("(hb :")&&!wb.includes("(hc :"));
ck("public_exact_baseline_application",pub.includes("actual196_ten_twelve_eleven_nine_two_predecessor_profile\n      k W d (by omega) hc hW h0 h1 h2 h3"));
ck("R_width_then_selection",pub.indexOf("have hR5")<pub.indexOf("actual_fourteen_affine_bits")&&pub.includes("actual_fourteen_affine_bits (k-2) (W-1) b c e r"));
ck("actual_final_bit_retained",types[2].full_source.includes("f = carry (columnSum r (W-1)) ((W-1)-4)")&&types[2].full_source.includes("[1, 1, 0, 0, f]"));
ck("selected_profile_exact",types[2].full_source.includes("[14, 10, 4, 5]")&&types[2].full_source.includes("[0, 1, 1, 0, 0]")&&types[2].full_source.includes("6 ≤ W"));
ck("whole_column_joins_preserved",(types[2].full_source.match(/∀ i : Nat, i < W →/g)||[]).length===2&&types[2].full_source.includes("Canonical (orbit 196 (k-1)) a W")&&types[2].full_source.includes("Canonical (orbit 196 (k-2)) r (W-1)"));
const gi=JSON.parse(R.global_intake.content),dep=deps.accepted_outer_one,gm=gi.modules.find(v=>v.module===dep.direct_module),used="actual196_outer_one_tail",gs=R.global_source.content,ip=gs.indexOf("theorem "+used)+8+used.length,gt=gs.slice(ip,gs.indexOf(":=",ip)).trim();
ck("accepted_global_source_pin",pin(gs,dep.current_read_source)&&pin(gs,gm.source));
ck("accepted_global_full_used_type",gt===dep.full_used_type&&gt===gm.full_public_types[dep.used_endpoint]);
ck("accepted_global_no_extra_time_or_width",gt.includes("(t : Nat)")&&!gt.includes("(hW :")&&!gt.includes("(hk :")&&gt.includes("columnSum d W 1 ≤ 10"));
ck("genuine_global_intake_pin",pin(R.global_intake.content,dep.genuine_saved_intake));
ck("genuine_global_intake_pass",gi.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&gi.checks_passed===518&&gi.checks_failed===0&&gi.blockers.length===0);
ck("global_object_binding",eq(gm.object,dep.modules.find(v=>v.module===dep.direct_module).object));
ck("source_only_status",api.native_acceptance===false&&JSON.parse(R.checkpoint.content).native_acceptance===false&&JSON.parse(R.open_ports.content).native_acceptance===false);
ck("open_ports_not_exclusion",JSON.parse(R.open_ports.content).status==="EXACT_LOCAL_CELL_DIAGNOSTICS_NOT_A_GLOBAL_EXCLUSION");
for(const q of I.scalar_results.results)ck("new_scalar."+q.name,q.failures.length===0&&q.matched>0);
return{checks:C,checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,types,preserved_declarations:oldNames,new_declarations:newNames.filter(n=>!oldNames.includes(n)),scalar_assignments:I.scalar_results.tested,scalar_matched:I.scalar_results.matched,scalar_failures:I.scalar_results.failures,global_used_type:gt,native_acceptance:false,operations:{native:0,original_endpoints:0,binary_reads:0,validators:0,source_edits:0,ref_mutations:0}};
}

function runAll(input) {
  const D = Function(input.digest_support.streaming_digests + ';return makeStreamingDigests();')();
  const H = Function('D', input.digest_support.hash_text + ';return hashText;')(D);
  return reviewSelected(input, H, block);
}
