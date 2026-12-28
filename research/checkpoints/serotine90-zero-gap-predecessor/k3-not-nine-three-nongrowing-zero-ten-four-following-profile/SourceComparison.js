function verifyZeroTenFourFollowingSource436(input,U) {
  const observations=[];
  const check=(name,ok,detail)=>observations.push({name,passed:!!ok,detail:detail||null});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const get=role=>{const key=input.roles[role];if(!key||!input.pool[key])throw Error("Missing direct body: "+role);return input.pool[key].body;};
  const count=(s,t)=>s.split(t).length-1;
  const declaration=(s,name)=>{const re=new RegExp("^private theorem "+name+"(?: |\\n)","m");const m=re.exec(s);if(!m)throw Error("Missing declaration: "+name);const tail=s.slice(m.index);const end=/\n(?:private theorem |private def |def |theorem |#print)/.exec(tail);return (end?tail.slice(0,end.index):tail).trimEnd()+"\n";};
  try {
    const source=get("source"),audit=get("audit"),map=JSON.parse(get("map"));
    const construction=JSON.parse(get("construction_packet")),inverse=JSON.parse(get("inverse"));
    const parent=get("parent_source"),first=JSON.parse(get("first_complete"));
    check("Every direct complete body matches its exact identity",Object.entries(input.pool).every(([git,w])=>git===w.record.computed_git_blob&&same(identity(w.body),w.record)),Object.keys(input.pool).length);
    check("Selected pair agrees with FirstComplete",same(input.pool[input.roles.source].record,first.source.record)&&same(input.pool[input.roles.audit].record,first.audit.record));
    check("FirstComplete preserves original8 and full17",first.shape.original_arguments===8&&first.shape.selected_application_arguments===17&&first.shape.caller_arguments_added===0);
    const parentName="global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile";
    const parentHead="theorem "+parentName+map.header+" :\n";
    const parentStart=parent.indexOf(parentHead),parentEnd=parent.indexOf(" := by\n",parentStart);
    check("Original8 header is literal in selected parent",parentStart>=0&&parentEnd>parentStart);
    const parentType=parent.slice(parentStart+parentHead.length,parentEnd);
    check("Whole exact parent is first conjunct",parentType===construction.parent_result&&source.includes("    (\n"+parentType+"\n    ) ∧\n"));
    check("Whole selected SAME witness tail is retained",construction.new_selected_tail===construction.old_selected_tail+" ∧\n"+construction.added_result&&parent.includes(construction.old_selected_tail));
    const selectedHead="theorem "+map.endpoint+map.header+" :\n";
    const selectedStart=source.indexOf(selectedHead),selectedEnd=source.indexOf(" := by\n",selectedStart);
    check("Public full dependent type equals the complete selected statement",selectedStart>=0&&source.slice(selectedStart+selectedHead.length,selectedEnd)===construction.full_result);
    check("Full8 audit is an explicit ordered imported application",audit.includes("example"+map.header+" :\n"+construction.full_result+" :=\n  "+map.endpoint+" t ell W d e g hCommon hK3"));
    check("Full17 audit is explicit and keeps all original inlets",audit.includes("example"+map.header+"\n"+construction.full17_binders+" :\n"+construction.selected_consequence+" :=\n  ("+map.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"));
    check("One axiom query names the selected endpoint",count(audit,"#print axioms "+map.endpoint)===1&&count(source,"#print axioms "+map.endpoint)===1);
    check("One whole-parent public application",count(construction.public_proof,"have hParent := "+parentName)===1);
    check("No public scalar solver or new induction",!/(?:\bomega\b|\bNat\.find\b|\binduction\b|\bstrongRecOn\b)/.test(construction.public_proof));
    check("No proof holes or new axiom declarations",!/^\s*(?:axiom\s|sorry\b|admit\b)/m.test(source));
    check("Exact ten-row predicate and new boundary are present",source.includes(map.row_predicate)&&count(map.row_predicate,"(x=")===10&&construction.added_result.includes("2*j+4≤L ∧"));
    for(const copy of map.copies) {
      const donor=input.pool[copy.donor];
      check("Literal copied declaration "+copy.name,!!donor&&declaration(source,copy.name)===copy.body&&declaration(donor.body,copy.name)===copy.body,copy.donor);
    }
    for(const item of map.arithmetic_helper_reviews) {
      const d=declaration(source,item.name),split=d.indexOf(" := by");
      const h=d.slice(0,split),binders=[...h.matchAll(/\(([^()]*) : Nat\)/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);
      check("Bounded scalar declaration "+item.name,split>=0&&binders<=6&&d.includes("omega"),{nat_arguments:binders});
    }
    check("Seven-Nat row assembly has no scalar solver",declaration(source,"four_rows")===construction.row_assembly&&!declaration(source,"four_rows").includes("omega"));
    check("All private declarations are accounted for",count(source,"private theorem ")===map.copies.length+map.arithmetic_helper_reviews.length+1);
    check("Original A/N/j is returned once from the selected parent",count(construction.public_proof,"hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen")===1&&construction.public_proof.includes("hIncoming,hNextLower,hNextUpper,hNoSix,hRemaining,hFollowing⟩"));
    check("Map ranges are derived from the inherited actual width",construction.public_proof.includes("four_rooms N L ell j hWidthA hEll hNextRoom")&&construction.public_proof.includes("hProfile.three (by rfl) (j+1) hRoom.2.2"));
    check("Three SAME nongrowing balances are used",count(construction.public_proof,"post_nongrowing_balance ")===3&&construction.public_proof.includes("rw [hQMap (j+1) hRoom.2.1,hROut,hBR,hRLNext,Nat.add_zero] at hRQ"));
    check("Growing G balance retains both predecessor and current reflected ports",construction.public_proof.includes("G (j+1)+G j+carry G (j+1)+backCarry G L (j+1) at hGrowing")&&construction.public_proof.includes("rw [hGj,hNine.1,hBackGEqual] at hGrowing"));
    check("Actual E guard is supplied internally after its low carry is proved",construction.public_proof.includes("rw [hELNext,Nat.zero_add] at hGuardNext")&&construction.public_proof.includes("hCoarse hENextNot3 hENextNot13 hENextNot18"));
    check("Repeated-four phase retains child4 with A low1/back0",construction.public_proof.includes("four_incoming_zero")&&construction.added_result.includes("backCarry (columnSum a N) N (j+1)=0 ∧")&&construction.added_result.includes("carry (columnSum a N) (j+2)=1 ∧"));
    const offsetName="P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset";
    check("Exactly three positive full14 offset applications",count(construction.public_proof,offsetName)===3&&get("half_width_source").includes("import P196.Direct196Nongrowth.GrowingMatchedOffset"));
    for(const offset of [2,3,4])check("Exact positive-offset inlet "+offset,construction.public_proof.includes("A N (j+1) 5 "+offset+" 1 hA ⟨Nat.succ_pos j,hNextRoom⟩ hGrowA"));
    check("The admitted ray is contract-only and not applied",!source.includes("GrowingMatchedNineFiniteRay")&&!source.includes("growing_matched_nine_ray_impossible")&&map.ray_boundary.used_as_proof_dependency===false&&get("ray_contract_source").includes("(hLow : carry m i = 0)"));
    check("Central boundary uses A symmetry and the exact incoming identity",construction.public_proof.includes("four_boundary_indices L j hBoundary")&&construction.public_proof.includes("rw [hABIndex,hIndices.2]")&&construction.public_proof.includes("hUUpper hLowEquation hBoundaryIncoming"));
    check("SAME E equality uses the two G9 phase equalities",construction.public_proof.includes("Nat.add_right_cancel (hNineNext.2.2.trans hOldEquality.symm)"));
    check("Inverse body pool has exact whole identities",Object.entries(inverse.pool).every(([git,w])=>git===w.record.computed_git_blob&&same(identity(w.body),w.record)));
    for(const pair of inverse.pairs) {
      let text=inverse.pool[pair.before].body,valid=true;
      for(const stage of pair.stages){valid=valid&&identity(text).computed_git_blob===stage.before;for(const p of stage.positions){valid=valid&&text.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before;text=text.slice(0,p.offset_utf16)+p.after+text.slice(p.offset_utf16+p.before.length);}valid=valid&&text===inverse.pool[stage.after].body;}
      valid=valid&&identity(text).computed_git_blob===pair.after;
      for(const stage of [...pair.stages].reverse()){for(const p of [...stage.positions].reverse()){valid=valid&&text.slice(p.offset_utf16,p.offset_utf16+p.after.length)===p.after;text=text.slice(0,p.offset_utf16)+p.before+text.slice(p.offset_utf16+p.after.length);}valid=valid&&text===inverse.pool[stage.before].body;}
      valid=valid&&text===inverse.pool[pair.before].body;
      check("Complete forward and reverse construction "+pair.path,valid,pair.stages.length);
    }
    const history=JSON.parse(get("history"));
    check("All preparation and metadata correction history is retained",history.prepublication_patches.length===6&&history.metadata_correction.source_comparison_invocations===0&&input.roles.map_before_history_wording&&input.roles.history_before_wording_correction);
    check("New review is source-only with closed predecessors unreplayed",input.history.original_source_comparison_invocations===0&&input.history.native===0&&input.history.finite_search===0&&input.history.ancestor_gate_replay===0);
    const failures=observations.filter(o=>!o.passed);
    return {schema:"p196-zero-ten-four-following-source-checks436-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_ONLY",observations,passed:observations.length-failures.length,failed:failures.length,manual_topics:map.manual_review.length,helper_assessments:map.arithmetic_helper_reviews.length,selected_source:input.pool[input.roles.source].record,selected_audit:input.pool[input.roles.audit].record,native_invocations:0};
  } catch(error) {
    return {schema:"p196-zero-ten-four-following-source-checks436-v1",status:"ERROR",observations,passed:observations.filter(o=>o.passed).length,failed:observations.filter(o=>!o.passed).length,error:String(error),native_invocations:0};
  }
}
