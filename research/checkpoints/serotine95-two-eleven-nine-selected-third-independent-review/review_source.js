function reviewSelectedThird(i,U,G){
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b,U)};},s=i.source.content,a=i.audit.content,m="P196.Actual196NongrowthAdjacency.TwoElevenNineSelectedThirdProfile",ep=m+".two_incoming_two_eleven_nine_selected_third_profile";
const ps=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?):=/gm)],as=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([A-Za-z0-9_.]+) ([^\n]+)/gm)];
C("exact source pair",i.pair==="526ccd39e20c07d135dcb949436f17a146cfc176");
C("complete source identity",eq(pin(s),i.expected_source)&&i.source.sha===i.expected_source.git_blob_sha1);
C("complete audit identity",eq(pin(a),i.expected_audit)&&i.audit.sha===i.expected_audit.git_blob_sha1);
C("one public theorem and full example",ps.length===1&&as.length===1&&m+"."+ps[0][1]===ep&&as[0][2]===ep);
const raw=ps[0][2],araw=as[0][1],full=raw.trim(),args=as[0][3].trim().split(/\s+/),imports=[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
C("full raw equality",raw===araw);
C("all12 original arguments",eq(args,["v","q","V","Q","hv","hq","hVQ","hvq","hW","h0","h1","h2"]));
const gr=i.generic_report.raw_public_types[i.generic_report.endpoints[0]],header=x=>x.slice(0,x.indexOf(" :\n    Admissible V v"));
C("entire original caller prefix unchanged",header(raw)===header(gr)&&header(raw).length>200);
C("only two public providers",eq(imports,["P196.Actual196NongrowthAdjacency.TwoElevenNineThirdColumnRefinement","P196.Actual196NongrowthAdjacency.TwoElevenNineWrapObstruction"]));
C("full same-history generic application",s.includes("P196.Actual196NongrowthAdjacency.TwoElevenNineThirdColumnRefinement.two_incoming_two_eleven_nine_third_profile\n      v q V Q hv hq hVQ hvq hW h0 h1 h2"));
C("full same-history wrap application",s.includes("P196.Actual196NongrowthAdjacency.TwoElevenNineWrapObstruction.growing_nine_wrap_same_join_impossible\n        v q V Q hv' hvG (by omega) hwidth hjoin hv2 hvl3 hvh3 hqh3"));
for(const [n,r,origin]of [["generic",i.generic_report,"49e3af4d6f4a6eb9e9e7f3b7a8574e62f1109f28"],["wrap",i.wrap_report,"8be5c197458bb7666013f15aad2d3f9cd61e4b56"]]){
C(n+" genuine native-pending provider",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===origin&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false);
C(n+" full complete types available",r.endpoints.length===1&&eq(r.raw_public_types,r.raw_expanded_types)&&eq(r.full_public_types,r.full_expanded_types));}

const fields=["Admissible V v ∧ Admissible Q q ∧","6 ≤ V ∧ 7 ≤ Q ∧ V+1 = Q ∧","nextWidth v V = Q ∧","(∀ i, i < Q → nextColumns v V i = q i) ∧","nextWidth q Q = Q ∧","carry q 3 = 0 ∧","[q 0,q 1,q 2] = [1,5,9] ∧","[carry q 0,carry q 1,carry q 2,carry q 3] = [0,0,0,0] ∧","[carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3)] = [0,0,1,1] ∧","∃ a c h : Nat, a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧","[v 0,v 1,v 2] = [10,4+9*a,5+9*c] ∧","[carry v 0,carry v 1,carry v 2,carry v 3] = [0,1,a,c] ∧","[carry v V,carry v (V-1),carry v (V-2),carry v (V-3)] = [1,a,c,h] ∧","(V = 6 → h = c)"];
fields.forEach((x,n)=>C("complete retained result block "+n,full.includes(x)));
const projections=[
["have hq3b : carry q 3 = b :=","(List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hql).2).2).2).1"],
["have hvG : carry v V = 1 :=","(List.cons.inj hvh).1"],
["have hv2 : v 2 = 9 :=","(List.cons.inj (List.cons.inj (List.cons.inj hvp).2).2).1"],
["have hvl3 : carry v 3 = 0 :=","(List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hvl).2).2).2).1"],
["have hvh3 : carry v (V-3) = 1 :=","(List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hvh).2).2).2).1"],
["have hqh3 : carry q (Q-3) = 1 :=","(List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hqh).2).2).2).1"]];
projections.forEach(([x,y],n)=>C("exact typed list coordinate "+n,s.includes(x)&&s.includes(y)));
C("q3 zero derived from actual b0",s.includes("hq3b.trans hbzero")&&s.includes("simpa only [hbzero,Nat.mul_zero,Nat.add_zero] using hqp")&&s.includes("simpa only [hbzero] using hql"));
C("bad arm exact width premise",s.includes("rcases hone with ⟨_hbOne,hV7,_hQ8,hvp,hvl,hvh⟩"));
C("both actual provider arms handled",s.includes("rcases hcases with hzero | hone")&&s.includes("exact False.elim ("));
C("no new scalar or admitted declaration",!/^private theorem/m.test(s)&&!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b/.test(s));
C("closed namespace and explicit settings",s.includes("namespace "+m+"\n")&&s.includes("end "+m)&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
C("both axiom commands",s.includes("#print axioms two_incoming_two_eleven_nine_selected_third_profile")&&a.includes("#print axioms "+ep));

const failed=checks.filter(x=>!x.pass);return{schema:"p196-independent-source-api-review-v1",status:failed.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95",reviewer_agent:"/root",author:"R134",source_author:"R134",authorship_disclosure:"Root independently reviewed R134's actual complete source and audit. Root suggested public boundary reuse and reviewed the providers; Root authored no selected consumer source.",independence_disclosure:"Independent of the source author, with prior API direction and provider review disclosed.",reviewed_commit:i.pair,source_pair:i.pair,module:m,source:{commit:i.pair,path:i.source_path,...pin(s)},audit:{commit:i.pair,path:i.audit_path,...pin(a)},endpoints:[ep],full_public_types:{[ep]:full},full_expanded_types:{[ep]:araw.trim()},raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:araw},full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,explicit_argument_counts:{[ep]:12},argument_order:{[ep]:args},direct_imports:imports,imports,source_axiom_commands:[ep],audit_axiom_commands:[ep],source_read_completely:true,audit_read_completely:true,checks_passed:checks.length-failed.length,checks_failed:failed.length,check_details:checks,blockers:failed,source_corrections_requested:[],mathematical_findings:i.findings,mathematical_findings_count:i.findings.length,provider_bindings:i.provider_bindings,pending_dependencies:["Original ZeroGapTwoElevenIncomingClock object custody","Generic third-column provider native acceptance","Wrap obstruction native acceptance","Selected consumer native acceptance"],observed_native_axioms:[],expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],native_actions:0,accepted_proof_reexecutions:0,original_endpoint_actions:0,scalar_census_invocations:0,binary_reads:0,archive_validator_actions:0,production_intake_invocations:0,native_acceptance:false,P196_status:"UNDECIDED",qualification:"Source/API review only of a same-history branch selection. The b1 arm is conditionally eliminated through public providers; the complete b0 arm survives. No [2,11,9] impossibility or global P196 decision is claimed."};}

