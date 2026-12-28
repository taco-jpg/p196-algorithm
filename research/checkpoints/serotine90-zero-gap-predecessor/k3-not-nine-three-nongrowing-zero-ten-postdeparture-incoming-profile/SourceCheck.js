function verifyZeroTenPostDepartureSource436(input,U) {
 const checks=[],check=(label,pass)=>checks.push({label,pass:!!pass});
 try {
  const B=r=>input.pool[input.roles[r]].body,J=r=>JSON.parse(B(r)),id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
  const S=B("source"),A=B("audit"),P=B("parent_source"),C=J("construction_packet"),M=J("map"),H=J("history"),V=J("inverse");
  function parts(s,name){const m="theorem "+name,i=s.indexOf(m),c=s.indexOf(" :\n",i),p=s.indexOf(" := by\n",c);return i<0||c<0||p<0?null:{header:s.slice(i+m.length,c),result:s.slice(c+3,p)};}
  function decl(s,name){const i=s.indexOf("private theorem "+name+" ");if(i<0)return null;const t=s.slice(i),n=t.slice(1).search(/^(?:(?:private )?(?:theorem|def) |#print|end )/m);return(n<0?t:t.slice(0,n+1)).trimEnd();}
  check("Selected source5772",id(S).computed_git_blob==="5772f0fc4f3f583f1ba3354138ce0aa79358eb2c");
  check("Selected audit1df3",id(A).computed_git_blob==="1df31704541c90606bda79d38de2668f8f9763e0");
  const custody=Object.entries(input.pool).map(([git,w])=>{const r=id(w.body);return{git,pass:r.computed_git_blob===git&&r.bytes===w.record.bytes&&r.sha256===w.record.sha256};});
  check("All direct whole bodies authenticate",custody.every(x=>x.pass));
  const old=parts(P,"global_not_nine_three_nongrowing_zero_ten_departure_half_width"),now=parts(S,C.endpoint);
  check("Original8 header unchanged",old&&now&&old.header===C.header&&now.header===C.header);
  check("Whole parent first conjunct literal",old&&now&&old.result===C.parent_result&&now.result==="    (\n"+old.result+"\n    ) ∧\n"+C.new_selected_tail);
  check("Same selected existential extended only",old.result.endsWith(C.old_selected_tail)&&C.new_selected_tail===C.old_selected_tail+C.added_result);
  check("Complete frozen proof retained",S.includes(" := by\n"+C.public_proof+"\n#print axioms "+C.endpoint));
  check("Single parent application",C.public_proof.split("global_not_nine_three_nongrowing_zero_ten_departure_half_width").length-1===1);
  check("Ordered selected original9 application",C.public_proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  check("Same a N j returned",C.public_proof.includes("exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap")&&C.public_proof.endsWith("hIncoming,hBounds.1,hBounds.2,hNoSix,hRemaining⟩\n"));
  check("Exact t-7 and t-6 canonical witnesses",C.public_proof.includes("(orbit 196 (t-7)) a N ha")&&C.public_proof.includes("(orbit 196 (t-6)) p L hHistory.1"));
  check("Caller has no added guard or room",C.header===M.original_header&&!C.header.includes("hGuard")&&!C.header.includes("hRoom"));
  for(const cp of C.copies)check("Literal copied "+cp.name,decl(S,cp.name)===cp.body&&decl(input.pool[cp.donor].body,cp.name)===cp.body);
  check("All11 new helper bodies retained",C.new_helper_names.length===11&&S.includes(C.new_helpers)&&M.new_helpers.map(x=>x.name).join("|")===C.new_helper_names.join("|"));
  check("Private inventory13",Array.from(S.matchAll(/^private theorem /gm)).length===13&&C.copies.length===2);
  check("New scalar maximum6 Nat",Math.max(...M.new_helpers.map(x=>x.nat_values))===6);
  check("Public solver absent",!(/\bomega\b/.test(C.public_proof)));
  check("No new induction or matched-offset application",!(/Nat\.(?:find|strongRecOn|recOn)|\binduction\b|physical_matched_growing_offset/.test(C.public_proof+C.new_helpers)));
  check("Room comes from inherited half-width",C.public_proof.includes("post_rooms N L j hWidthA hHalf")&&decl(S,"post_rooms").includes("(hHalf : 2*j+3≤L)"));
  check("Exact reflected column and carry indices",C.public_proof.includes("post_mirror_index N L j hWidthA")&&C.public_proof.includes("post_back_index N L j hWidthA")&&C.added_result.includes("columnSum a N (L-3-j)")&&C.added_result.includes("carry (columnSum a N) (L-2-j)"));
  check("Actual incoming map applied at j+1",C.public_proof.includes("hActualMap (j+1) hRoom.2.1")&&C.public_proof.includes("(Nat.succ_pos j) hRoom.1 hGrowA"));
  check("Exact ordinary and reflected A recurrences",C.public_proof.includes("have hLowNext : carry A (j+2)=(A (j+1)+1)/10")&&C.public_proof.includes("(folded_carry_transition A N (j+1) hRoom.1 hA.2.2.2.1).2"));
  check("Incoming scalar cancellation retains both equations",decl(S,"post_incoming_identity").includes("(hGrow : u+10*(c+1)=a+(x+10)+1+b)")&&decl(S,"post_incoming_identity").includes("(hLow : z+10*c=a+1) : u=x+z+b"));
  check("Output and bit bounds explicit",C.public_proof.includes("(output_bounded A (j+1)) (backCarry_bounded A N (j+1) hA.2.2.1) hIncoming"));
  check("Departure-six ports selected from whole row predicate",decl(S,"post_six_ports").includes("ZeroTenDepartureRows 6 y z w h k n")&&decl(S,"post_six_ports").includes("y=14 ∧ h=1 ∧ k=1 ∧ n=1"));
  check("U16/T13 equation exact",decl(S,"post_u_sixteen_t_thirteen").includes("(he : t+10*(u/10+1)=2*u+b) : t≤13"));
  check("T13/R8 equation exact",decl(S,"post_t_thirteen_r_eight").includes("(he : r+10*((t+1)/10+1)=2*t+1+b) : r≤8"));
  check("Reflected lower inlet exact",decl(S,"post_reflected_lower").includes("(hb : b≤1) (he : 1=(r+b)/10) : 9≤r"));
  check("All following reflected bounds supplied",C.public_proof.includes("(backCarry_bounded u L (j+2) hu.2.2.1)")&&C.public_proof.includes("(backCarry_bounded (T u L) L (j+2) hT.2.2.1)")&&C.public_proof.includes("(backCarry_bounded (R u L) L (j+2) hR.2.2.1)"));
  check("No following actual guard invoked",!C.public_proof.includes("hProfile.three")&&M.no_new_following_guard===true);
  check("Full8 imported audit literal",A.includes("example"+C.header+" :\n"+C.full_result+" :=\n  "+C.endpoint+" t ell W d e g hCommon hK3"));
  check("Full17 imported audit literal",A.includes("example"+C.header+"\n"+C.full17_binders+" :\n"+C.selected_consequence+" :=\n  ("+C.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  check("Exact two audit examples and public query",Array.from(A.matchAll(/^example/gm)).length===2&&Array.from(A.matchAll(/^#print axioms /gm)).length===1);
  check("Imports target exact parent/new module",S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth\n")&&A.startsWith("import P196.Direct196Nongrowth."+C.module+"\n"));
  check("No admitted holes or introduced axiom",!(/\b(?:sorry|admit)\b|^axiom /m.test(S+A)));
  check("Creation2/2/2/3",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3);
  for(const pair of V.pairs){const b=V.pool[pair.before.computed_git_blob].body,a=V.pool[pair.after.computed_git_blob].body,f=pair.stages[0],r=pair.reverse[0];check("Forward "+pair.role,b===""&&f.at_utf8===0&&f.delete===""&&f.insert===a&&id(a).computed_git_blob===pair.after.computed_git_blob);check("Reverse "+pair.role,r.at_utf8===0&&r.delete===a&&r.insert===""&&id(b).computed_git_blob===pair.before.computed_git_blob);}
  check("FirstComplete retains selected pair",J("first_complete").complete_source.body===S&&J("first_complete").complete_audit.body===A);
  check("No selected correction before comparison",H.selected_source_corrections===0&&H.selected_audit_corrections===0&&H.comparison_invocations_before===0);
  check("Closed parent author and peer included",input.roles.parent_index==="17cd84f8745a919e98a1436d4a1f0714860aaa3c"&&input.roles.parent_peer_index==="3011e26724490fc1c4342069695f85e3fa647f97");
  check("No native/finite/ancestor replay",input.native_calls===0&&input.finite_search_calls===0&&input.ancestor_replays===0);
  return {schema:"p196-zero-ten-postdeparture-checks436-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISON",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,custody,manual_topics:M.manual_topics.length,source:id(S),audit:id(A),native_calls:0,ancestor_replays:0};
 } catch(error){return{schema:"p196-zero-ten-postdeparture-checks436-v1",status:"ERROR",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,error:String(error),native_calls:0,ancestor_replays:0};}
}
