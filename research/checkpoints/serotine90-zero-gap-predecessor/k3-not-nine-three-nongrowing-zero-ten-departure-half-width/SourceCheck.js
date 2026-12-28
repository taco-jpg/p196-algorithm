function verifyHalfWidthSource436(input,U) {
  const checks=[];
  const check=(label,pass)=>checks.push({label,pass:!!pass});
  try {
    const B=role=>input.pool[input.roles[role]].body;
    const J=role=>JSON.parse(B(role));
    const S=B("source"),A=B("audit"),P=B("parent_source"),C=J("construction_packet"),M=J("map"),H=J("history"),V=J("inverse");
    const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
    function parts(s,name) {
      const marker="theorem "+name,i=s.indexOf(marker),c=s.indexOf(" :\n",i),p=s.indexOf(" := by\n",c);
      if(i<0||c<0||p<0)return null;
      return {header:s.slice(i+marker.length,c),result:s.slice(c+3,p)};
    }
    function decl(s,name) {
      const i=s.indexOf("private theorem "+name+" ");
      if(i<0)return null;
      const t=s.slice(i),n=t.slice(1).search(/^(?:(?:private )?(?:theorem|def) |#print|end )/m);
      return (n<0?t:t.slice(0,n+1)).trimEnd();
    }
    check("Selected source identity",id(S).computed_git_blob==="d000885328bebf1f5be8f1580e7479c99e7a56f0");
    check("Selected audit identity",id(A).computed_git_blob==="fc46f729f2f93784ce0b6fe3739288d5ebe2d67d");
    const custody=Object.entries(input.pool).map(([git,w])=>{const r=id(w.body);return{git,pass:r.computed_git_blob===git&&r.bytes===w.record.bytes&&r.sha256===w.record.sha256};});
    check("All complete direct bodies authenticate",custody.every(x=>x.pass));
    const pp=parts(P,"global_not_nine_three_nongrowing_zero_ten_first_departure"),np=parts(S,C.endpoint);
    check("Original8 header literal",pp&&np&&pp.header===C.header&&np.header===C.header);
    check("Entire parent first conjunct",pp&&np&&pp.result===C.parent_result&&np.result==="    (\n"+pp.result+"\n    ) ∧\n"+C.new_selected_tail);
    check("Only selected-result addition is half-width",pp.result.endsWith(C.old_selected_tail)&&C.new_selected_tail===C.old_selected_tail+" ∧\n        2*j+3≤L");
    check("Public proof exact construction",S.includes(" := by\n"+C.public_proof+"\n#print axioms "+C.endpoint));
    check("Public omega absent",!(/\bomega\b/.test(C.public_proof)));
    check("One parent invocation",C.public_proof.split("global_not_nine_three_nongrowing_zero_ten_first_departure").length-1===1);
    check("Ordered original selected operands",C.public_proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
    check("Same a N j data returned",C.public_proof.includes("exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap")&&C.public_proof.endsWith("hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf⟩\n"));
    check("No caller guard or room added",C.header===M.original_header&&!C.header.includes("hGuard")&&!C.header.includes("hRoom"));
    check("Positive offset6 ordered application",C.public_proof.includes("physical_matched_growing_offset A N 1 1 6 1 hA")&&M.accepted_offset_call.arguments.length===14);
    check("One accepted offset application",C.public_proof.split("physical_matched_growing_offset").length-1===1);
    check("Existing offset source and admission bound",input.roles.IncomingOffsetExistingFull14==="915632d984e9d9d1b0cc9ec3d93acb56a58064be"&&input.roles.IncomingOffsetExistingAdmission==="388e436397c3bc1986c3d479c1d6fbd05248e394");
    for(const c of C.copies)check("Literal copied "+c.name,decl(S,c.name)===c.body&&decl(input.pool[c.donor].body,c.name)===c.body);
    check("All new helper definitions retained",C.new_helper_names.length===17&&S.includes(C.new_helpers)&&M.new_helpers.map(x=>x.name).join("|")===C.new_helper_names.join("|"));
    check("Exact private inventory",Array.from(S.matchAll(/^private theorem /gm)).length===21&&C.copies.length===4);
    check("New small-helper maximum4 Nat values",Math.max(...M.new_helpers.map(x=>x.nat_values))===4);
    check("Reflected-prefix assembly solver-free",!decl(S,"half_reflection_lower").includes("omega"));
    check("Central-row inherited exclusion explicit",decl(S,"half_central_row").includes("(hNotThree : w≠3)")&&C.public_proof.includes("hCentralRows hGNot3"));
    check("Central carry indices exact",C.public_proof.includes("half_center_next L j hCenter")&&C.public_proof.includes("half_center_current L j hCenter")&&C.public_proof.includes("half_center_mirror L j hCenter"));
    check("Actual all-column guard at j+1",C.public_proof.includes("(hProfile.three (by rfl) (j+1) hNextEll).1")&&B("profiled_frontier").includes("three : k = 3 → ThreeProfile L e"));
    check("G map domain explicit",C.public_proof.includes("hMapE (j+1) hNextEll")&&C.public_proof.includes("have hNextRoom : j+1<L := half_center_room L j hCenter"));
    check("Both E guard carries coincide",C.public_proof.includes("half_center_e_mirror L ell j hEll hCenter")&&C.public_proof.includes("(carry E (j+1)+carry E (j+1))"));
    check("Strict width uses excluded equality",C.public_proof.includes("have hHalf := half_strict L j hWeak hNotCentered"));
    check("No new induction",!(/Nat\.(?:find|strongRecOn|recOn)|\binduction\b/.test(C.public_proof+C.new_helpers)));
    check("Full8 imported example literal",A.includes("example"+C.header+" :\n"+C.full_result+" :=\n  "+C.endpoint+" t ell W d e g hCommon hK3"));
    check("Full17 imported example literal",A.includes("example"+C.header+"\n"+C.full17_binders+" :\n"+C.selected_consequence+" :=\n  ("+C.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"));
    check("Two examples and one public axiom query",Array.from(A.matchAll(/^example/gm)).length===2&&Array.from(A.matchAll(/^#print axioms /gm)).length===1);
    check("Exact new imports",S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture\nimport P196.Direct196Nongrowth.GrowingMatchedOffset\n")&&A.startsWith("import P196.Direct196Nongrowth."+C.module+"\n"));
    check("No admitted holes or new axiom",!(/\b(?:sorry|admit)\b|^axiom /m.test(S+A)));
    check("Creation2/2/2/3",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3);
    for(const pair of V.pairs) {
      const b=V.pool[pair.before.computed_git_blob].body,a=V.pool[pair.after.computed_git_blob].body,f=pair.stages[0],r=pair.reverse[0];
      check("Forward "+pair.role,b===""&&f.at_utf8===0&&f.delete===""&&f.insert===a&&id(a).computed_git_blob===pair.after.computed_git_blob);
      check("Reverse "+pair.role,r.at_utf8===0&&r.delete===a&&r.insert===""&&id(b).computed_git_blob===pair.before.computed_git_blob);
    }
    check("FirstComplete retains pair",J("first_complete").complete_source.body===S&&J("first_complete").complete_audit.body===A);
    check("Selected correction count0",H.selected_source_corrections===0&&H.selected_audit_corrections===0);
    check("Both parent states preserved",input.roles.parent_before_source==="b7dfa8a347d28419d4df3119cf348f3fb163b0df"&&input.roles.parent_source==="f6e1f8df319bcca21a4b3a08dbb14e5dee53357f");
    check("Late parent peer bound externally",input.roles.parent_late_peer_index==="7967958d87cfde3792bcd252d08521605e335643"&&input.roles.parent_late_peer_review==="6b60c0a9a011d8d359a9043e7be390660c46a5af");
    check("Recovery did not dispatch comparison",H.runtime_recovery.source_comparison_entries===0&&H.runtime_recovery.external_tool_operations_in_replaced_cell===0);
    check("No native, finite, ancestor replay",input.new_native_invocations===0&&input.new_finite_search_invocations===0&&input.old_gate_replays===0);
    return {schema:"p196-zero-ten-half-width-source-checks436-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISON",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,custody,manual_topics:M.manual_topics.length,source:id(S),audit:id(A),native_calls:0,old_gate_replays:0};
  } catch(error) {
    return {schema:"p196-zero-ten-half-width-source-checks436-v1",status:"ERROR",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,error:String(error),native_calls:0,old_gate_replays:0};
  }
}
