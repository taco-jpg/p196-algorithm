function checkEarlier001Peer433(input,U){
 const out=[],bySha=new Map(input.bodies.map(x=>[x.record.computed_git_blob,x]));
 const B=r=>{const x=bySha.get(input.roles[r]);if(!x)throw Error("Missing role "+r);return x.body};
 const J=r=>JSON.parse(B(r));
 const norm=s=>s.replace(/\s+/g,"");
 const need=(b,m)=>{if(!b)throw Error(m)};
 const D=Function(B("declaration_parser")+";return parseDH16Declaration;")();
 const A=Function(B("audit_parser")+";return parseZeroSixteenAudits437;")();
 const names=["physical001_second_profiles","profile_bounds","profile_after_head_exclusions","nine_profile"];
 const observe=(name,fn)=>{try{fn();out.push({name,status:"PASS"});}catch(e){out.push({name,status:"FAIL",error:String(e.message||e)});}};
 const decl={};let source,physical,profile;
 observe("Whole source custody, unchanged FirstComplete 和 exact new-file creation record",()=>{
   need(input.bodies.length===input.whole_bodies,"Whole body count");
   for(const x of input.bodies)U.assertIdentity(U.rawIdentity(U.utf8Encode(x.body,33554432)),x.record,"frozen body");
   source=B("source");
   const first=J("first"),creation=J("author_creation"),index=J("author_index");
   need(first.source.body===source&&first.audit.body===B("audit"),"First pair changed");
   need(index.selected.source.computed_git_blob===input.roles.source&&index.selected.audit.computed_git_blob===input.roles.audit,"Selected index");
   need(creation.replacement_stages===0&&creation.old_selected_edits===0,"Creation edit history");
   need(creation.full_bodies.find(x=>x.role==="source").body===source&&creation.full_bodies.find(x=>x.role==="audit").body===B("audit"),"Complete creation bodies");
   need(creation.source_first_and_selected.computed_git_blob===input.roles.source,"Creation source identity");
   need(J("author_checks").passed===9&&J("author_checks").failed===0,"Retained first author result");
 });
 observe("Four exact full9/8/10/9 audit contracts 和 three physical lets",()=>{
   source=source||B("source");
   const audits=A(B("audit")),expected=[9,8,10,9];
   need(audits.length===4,"Audit count");
   for(let i=0;i<names.length;i++){
     const d=decl[names[i]]=D(source,names[i]);
     need(d.args.length===expected[i]&&audits[i].args.length===expected[i],"Argument count "+names[i]);
     need(norm(d.header)===norm(audits[i].header)&&norm(d.result)===norm(audits[i].result),"Complete imported type "+names[i]);
     const call="P196.Direct196Nongrowth.Earlier001SecondColumn."+names[i]+" "+d.args.join(" ");
     need(norm(audits[i].proof)===norm(call),"Ordered imported application "+names[i]);
   }
   physical=decl[names[0]];
   need(JSON.stringify(physical.args)==='["u","L","hu","hL","hu0","hcU","hcV","hcR","hG"]',"Raw9 names");
   need((physical.result.match(/\blet\b/g)||[]).length===3,"Physical result lets");
   need(!/\b(?:Canonical|orbit|hn|CommonFrame)\b/.test(physical.header),"Added actual-domain premise");
   for(const n of ["SecondProfiles",...names])need(B("audit").includes("#print axioms P196.Direct196Nongrowth.Earlier001SecondColumn."+n),"Axiom query "+n);
 });
 observe("Complete six factored families retain all eighteen profiles 和 free bits",()=>{
   source=source||B("source");
   profile=source.slice(source.indexOf("def SecondProfiles "),source.indexOf("private theorem bit_cases")).trim();
   const expected="def SecondProfiles (a b c z h k j : Nat) : Prop := k ≤ 1 ∧ j ≤ 1 ∧ ((a = 4 ∧ b = 9 ∧ c = 9 ∧ z = 9 ∧ h = 1 ∧ k = 1 ∧ j = 1) ∨ (a = 7 ∧ b = 14 ∧ c = 9 ∧ z = 9 ∧ h = 0 ∧ k = 1 ∧ j = 1) ∨ (a = 7 ∧ b = 15 ∧ c = 10 + k ∧ z = k ∧ h = 1) ∨ (a = 8 ∧ b = 16 ∧ c = 12 + k ∧ z = 2 + k ∧ h = 0) ∨ (a = 8 ∧ b = 17 ∧ c = 14 + k ∧ z = 4 + k ∧ h = 1) ∨ (a = 9 ∧ b = 18 ∧ c = 16 + k ∧ z = 6 + k ∧ h = 0))";
   need(norm(profile)===norm(expected),"Factored profile definition");
   const factored=J("source_map").factored_profiles;
   need(factored.length===6&&factored.slice(2).every(x=>x.k==="0/1"&&x.j==="0/1"),"Free-bit map");
 });
 observe("Universal scalar premises 和 explicit subtraction/case proof interface",()=>{
   const mid=D(B("source"),"middle_second_bound"),sc=D(B("source"),"scalar_profiles");
   for(const text of ["(hb : b ≤ 18)","(hk : k ≤ 1)","(hj : j ≤ 1)","(hkOuter : 1 = (b + k) / 10)","(hc : c + 10 * (b / 10 + 1) = 2 * b + k)","(hjOuter : 1 = (c + j) / 10)"])
     need(norm(mid.header).includes(norm(text)),"Middle inlet "+text);
   need(norm(mid.result)===norm("b = 9 ∨ b = 14 ∨ 15 ≤ b"),"Middle cover");
   for(const text of ["(hh : h ≤ 1)","(hk : k ≤ 1)","(hj : j ≤ 1)","(ha : a + h ≤ 9)","(hb : b = 2 * a + h)","(hz : z + 10 * (c / 10 + 1) = c + 10)"])
     need(norm(sc.header).includes(norm(text)),"Scalar inlet "+text);
   need(norm(sc.result)==="SecondProfilesabczhkj","Scalar result operands");
   for(const text of ["have hb18 : b ≤ 18 := by omega","middle_second_bound b c k j hb18 hk hj hkOuter hc hjOuter","solve_sum c (10 * (b / 10 + 1)) (2 * b + k) hc","rcases hkCases with rfl | rfl","rcases hjCases with rfl | rfl","unfold SecondProfiles <;> decide"])
     need(norm(sc.proof).includes(norm(text)),"Scalar proof contract "+text);
 });
 observe("SAME001 admissibility, outer emissions 和 returned width contracts",()=>{
   physical=physical||D(B("source"),names[0]);
   const p=norm(physical.proof),r=norm(physical.result);
   for(const text of ["admissible_next u L hu","admissible_next v L hv","next_column_no_overflow u L 0 hu.1 hu.2.2.2.1 hcU","next_column_no_overflow v L 0 hv.1 hv.2.2.2.1 hcV","next_column_overflow_outer r L hr.1 hcR","folded_carry_transition r L 0 hr.1 hr.2.2.2.1"])
     need(p.includes(norm(text)),"Foundation outer application "+text);
   for(const text of ["v 0 = 4","r 0 = 9","carry u (L - 1) = 0","carry v (L - 1) = 1","carry r (L - 1) = 1","nextWidth u L = L","nextWidth v L = L","nextWidth r L = L + 1"])
     need(r.includes(norm(text)),"Returned outer/width "+text);
   const outer=D(B("foundation"),"next_column_overflow_outer");
   need(norm(outer.result)===norm("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"),"Foundation growing outer API");
 });
 observe("Exact second-column reflected indices 和 current-low growing balance",()=>{
   physical=physical||D(B("source"),names[0]);
   const p=norm(physical.proof);
   for(const row of ["u","v","r"]){
     need(p.includes(norm("folded_carry_transition "+row+" L 1 (by omega) h"+row+".2.2.2.1")),"Reflected equation "+row);
     need(p.includes(norm("carry_bounded "+row+" L h"+row+".2.2.1 (L - 2) (Nat.sub_le L 2)")),"Actual reflected bit bound "+row);
   }
   for(const text of [
     "0 = (u 1 + carry u (L - 2)) / 10",
     "1 = (v 1 + carry v (L - 2)) / 10",
     "1 = (r 1 + carry r (L - 2)) / 10",
     "v 1 = 2 * u 1 + carry u (L - 2)",
     "r 1 + 10 * (v 1 / 10 + 1) = 2 * v 1 + carry v (L - 2)",
     "next_column_overflow_interior r L 1 (by decide) (by omega) hr.2.2.2.1 hcR",
     "change g 1 + 10 * (carry r 2 + carry r (L - 1 + 1)) = r 1 + r 0 + carry r 1 + carry r (L - 1) at hg1eq",
     "g 1 + 10 * (r 1 / 10 + 1) = r 1 + 10",
     "scalar_profiles (u 1) (v 1) (r 1) (g 1) (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) hh hk hj huBound hv1eq' hvHighEq' hr1eq' hrHighEq' hg1eq'"
   ])need(p.includes(norm(text)),"Second-column join "+text);
   const api=D(B("foundation"),"next_column_overflow_interior");
   need(norm(api.result)===norm("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"),"Current low API");
   need(norm(physical.header).includes(norm("(hL : 2 ≤ L)")),"L2 domain");
 });
 observe("Corollaries preserve explicit head exclusions 和 exact nine histories",()=>{
   const bounds=decl.profile_bounds||D(B("source"),"profile_bounds");
   const cut=decl.profile_after_head_exclusions||D(B("source"),"profile_after_head_exclusions");
   const nine=decl.nine_profile||D(B("source"),"nine_profile");
   need(norm(bounds.result)===norm("(a = 4 ∨ a = 7 ∨ a = 8 ∨ a = 9) ∧ (z ≤ 7 ∨ z = 9)"),"Profile bounds");
   need(norm(cut.header).includes(norm("(hn2 : z ≠ 2) (hn7 : z ≠ 7)")),"Explicit head exclusions");
   need(norm(cut.result)===norm("z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 9"),"Seven remaining values");
   need(norm(nine.result)===norm("c = 9 ∧ k = 1 ∧ j = 1 ∧ ((a = 4 ∧ b = 9 ∧ h = 1) ∨ (a = 7 ∧ b = 14 ∧ h = 0))"),"Nine histories");
 });
 observe("Literal utility provenance, Foundation-only import 和 preserved status/history",()=>{
   const imports=[...B("source").matchAll(/^import ([^\n]+)/gm)].map(x=>x[1].trim());
   need(JSON.stringify(imports)==='["P196.Foundations.LychrelDigitSums"]',"Import scope");
   for(const name of ["bit_cases","solve_sum"])need(D(B("source"),name).declaration===D(B("reference100"),name).declaration,"Literal utility "+name);
   const text=B("source").replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   need(!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(text),"Proof hole/native escape");
   const manual=J("manual");need(manual.private_declarations===4&&manual.new_private_declarations===2&&manual.literal_copies===2&&manual.max_private_Nat_values===7,"Helper inventory");
   need(manual.topics.length===16&&manual.concrete_source_defects.length===0,"Completed manual review");
   need(J("author_review").later_pre_dispatch_event.status==="ABORTED_BEFORE_DISPATCH","Late author preparation history");
   need(input.before_comparison.independent===0&&input.before_comparison.native===0&&input.status==="SOURCE_ONLY_UNCOMPILED","Comparison/native baseline");
 });
 return{schema:"P196.Earlier001SecondColumn.Independent433.Checks.v1",status:out.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY":"FAIL_PRESERVED",invocations:1,total:out.length,passed:out.filter(x=>x.status==="PASS").length,failed:out.filter(x=>x.status!=="PASS"),observations:out,native:0,author_replay:0,provider_replay:0,scalar_enumeration:0,inverse:0,rank:0,model:0};
}
