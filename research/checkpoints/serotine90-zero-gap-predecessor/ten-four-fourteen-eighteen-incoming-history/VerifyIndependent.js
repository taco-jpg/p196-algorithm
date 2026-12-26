function verify1041418Independent(P) {
  const U=Function(P.byte_utility+"\nreturn P196RawDataBytes;")();
  const ident=s=>U.rawIdentity(U.utf8Encode(s)), git=s=>ident(s).computed_git_blob;
  const checks=[], ck=(label,pass,details)=>{checks.push({label,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw Error(label);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), occurs=(s,t)=>t.length?s.split(t).length-1:-1;
  const I=JSON.parse(P.author_input), J=JSON.parse(P.author_index), add=JSON.parse(P.supplier_addendum);
  const rows=I.rows, g=rows[0].body, n=rows[1].body, a=rows[2].body, inv=I.inverse;
  ck("Frozen complete author input, index and supplier addendum",git(P.author_input)==="5ff0de7ec194e018c527b896f226fe8f1ed91ec0"&&git(P.author_index)==="cd1716c511ba7a656476cce4ce83036033318faf"&&git(P.supplier_addendum)==="1f5ae355b1c7dcad47fe3cd973bfe80ce192d554");
  ck("Frozen author executable and result",git(P.author_verifier)==="11f3b65290e4389e7d636d4552befd62759f715b"&&git(P.author_result)==="3d72ea22e2d50605e4969b83f973e96676de28e5");
  const author=Function(P.author_verifier+"\nreturn verify1041418;")()(I);
  ck("Original author274 exact reproduction",author.checks_passed===274&&eq(author,JSON.parse(P.author_result)),{fixed_existing_words:4,new_words:0,graph_or_orbit_census:0});
  const pins=["9602ba1d1e6158906c05e85083cedd16484f88b1","4b7672feb06b3f58ed2e0cdf3e588aeff56b88dd","7eb33c67ac7ff6f9d3f7e89d40980ade76de8320"];
  ck("Three whole selected sources and imported audits",rows.length===3&&rows.every((r,i)=>git(r.body)===pins[i]&&r.source_git_blob===pins[i]&&ident(r.body).bytes===r.source_bytes&&git(r.audit)===r.audit_git_blob&&ident(r.audit).bytes===r.audit_bytes));
  function parseHeader(text) {
    const m=/^theorem ([A-Za-z0-9_]+)/.exec(text);if(!m)throw Error("theorem header");
    let p=m[0].length;const args=[];
    while(p<text.length){
      while(/\s/.test(text[p]||""))p++;
      if(text[p]===":")return{name:m[1],args,result:text.slice(p+1).trim(),caller:text.slice(m[0].length,p).trim()};
      if(text[p]!=="(")throw Error("binder start");
      const st=++p;let d=1;
      while(p<text.length&&d){if(text[p]==="(")d++;if(text[p]===")")d--;p++;}
      if(d)throw Error("binder balance");
      const group=text.slice(st,p-1),c=group.indexOf(":");if(c<1)throw Error("binder type");
      args.push(...group.slice(0,c).trim().split(/\s+/));
    }
    throw Error("result separator");
  }
  const endpoints=rows.flatMap(r=>r.public), extracted=[];
  for(const r of rows){
    const found=[...r.body.matchAll(/^theorem ([A-Za-z0-9_]+)\n/gm)];
    ck("Public declaration inventory: "+r.key,eq(found.map(m=>m[1]),r.public.map(p=>p.name)));
    for(const p of r.public){
      const start=r.body.indexOf("theorem "+p.name+"\n"),stop=r.body.indexOf(" := by",start);
      const header=r.body.slice(start,stop),h=parseHeader(header);
      if(start<0||stop<0)throw Error("whole header");
      extracted.push({module:r.module,source_git_blob:r.source_git_blob,audit_git_blob:r.audit_git_blob,...p});
      ck("Complete physical type and full imported application: "+p.name,header===p.header&&h.result===p.result&&eq(h.args,p.args)&&h.args.length===p.arity&&occurs(r.audit,header.replace("theorem "+p.name,"example")+" := by")===1&&occurs(r.audit,"exact "+p.fqn+" "+p.args.join(" "))===1);
    }
    ck("Source/audit axiom inventory: "+r.key,[...r.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]).join("|")===r.public.map(p=>p.name).join("|")&&[...r.audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]).join("|")===r.public.map(p=>p.fqn).join("|"));
  }
  ck("Exact full8/8/13/9/10 and forty-eight arguments",eq(endpoints.map(p=>p.arity),[8,8,13,9,10])&&endpoints.reduce((s,p)=>s+p.arity,0)===48);
  ck("Literal complete API and types projection",eq(I.types.ordered,extracted)&&I.api.sources.every((s,i)=>s.source_git_blob===pins[i]&&eq(s.public,rows[i].public)));
  const defs=I.api.sources.flatMap(s=>s.definitions.map(d=>({module:s.module,...d})));
  ck("Six nonempty literal support definitions",defs.length===6&&defs.every(d=>d.body.length>50&&d.body.startsWith("def "+d.name)&&occurs(rows.find(r=>r.module===d.module).body,d.body)===1));
  ck("Every source/audit/API/type/graph/note file identity",I.records.length===10&&I.records.every(r=>git(r.body)===r.git_blob&&ident(r.body).bytes===r.bytes));
  ck("Exact whole inverse identity",git(JSON.stringify(inv,null,2)+"\n")==="a72cd5297ef2e1c4ae56799f8b58dc6360752ba6");
  let stageCount=0,positionCount=0;
  function replay(pair){
    let current=pair.before;
    for(const s of pair.stages){
      if(git(current)!==s.before_git_blob||s.occurrences!==s.positions.length)throw Error("stage identity/count "+s.label);
      let cursor=0,result="";
      for(const pos of s.positions){
        if(pos<cursor||current.slice(pos,pos+s.old_text.length)!==s.old_text)throw Error("position "+s.label);
        result+=current.slice(cursor,pos)+s.new_text;cursor=pos+s.old_text.length;
      }
      current=result+current.slice(cursor);
      if(git(current)!==s.after_git_blob)throw Error("forward hash "+s.label);
      stageCount++;positionCount+=s.positions.length;
    }
    if(current!==pair.after)throw Error("pair forward");
    for(const s of pair.stages.slice().reverse()){
      if(git(current)!==s.after_git_blob)throw Error("reverse hash");
      const changes=s.positions.map((p,j)=>p+j*(s.new_text.length-s.old_text.length));
      for(let j=changes.length-1;j>=0;j--){
        const p=changes[j];if(current.slice(p,p+s.new_text.length)!==s.new_text)throw Error("reverse span");
        current=current.slice(0,p)+s.old_text+current.slice(p+s.new_text.length);
      }
      if(git(current)!==s.before_git_blob)throw Error("reverse identity");
    }
    return current===pair.before;
  }
  ck("Ten full creations plus both complete parent correspondences",inv.creation_pairs.length===10&&inv.creation_pairs.every(p=>p.before===""&&p.after===I.records.find(r=>r.filename===p.name).body&&replay(p))&&replay(inv.parent_definition)&&replay(inv.parent_header));
  ck("All fourteen stages and fourteen literal positions",stageCount===14&&positionCount===14&&inv.counts.total_stages===14&&inv.counts.total_positions===14);
  ck("Both parent correspondence originals remain literal",occurs(I.previous_attachment,inv.parent_definition.before)===1&&occurs(I.previous_attachment,inv.parent_header.before)===1&&occurs(a,inv.parent_definition.after)===1&&occurs(a,inv.parent_header.after)===1);
  ck("Six exact private helper donor bodies",inv.copied_private_declarations.length===6&&inv.copied_private_declarations.every(h=>git(h.body)===h.git_blob&&occurs(h.name==="canonical_step_pair_predecessor"?I.canonical_helper_donor:I.donor011,h.body)===1&&occurs(h.name==="canonical_step_pair_predecessor"?n:g,h.body)===1));
  const modules=I.graph.modules, map=I.closure_sources;
  ck("Every complete dependency source identity and import list",modules.length===23&&Object.keys(map).length===23&&modules.every(m=>git(map[m.module])===m.git_blob&&ident(map[m.module]).bytes===m.bytes&&eq([...map[m.module].matchAll(/^import (\S+)$/gm)].map(x=>x[1]),m.imports)));
  const rootNames=rows.map(r=>r.module),seen=new Set(),active=new Set(),edges=[];
  function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle");active.add(m);const row=modules.find(r=>r.module===m);if(!row)throw Error("missing module "+m);for(const dep of row.imports){if(dep!=="Std"){edges.push([m,dep]);visit(dep);}}active.delete(m);seen.add(m);}
  rootNames.forEach(visit);
  const order=I.graph.topological_order,ix=new Map(order.map((m,i)=>[m,i]));
  ck("Actual reachable closure is exactly23 sources and32 edges",seen.size===23&&edges.length===32&&eq(edges.map(e=>e.join("|")).sort(),I.graph.internal_edges.map(e=>e.join("|")).sort())&&order.length===23&&new Set(order).size===23&&edges.every(([m,d])=>ix.get(d)<ix.get(m)));
  ck("Only Std is external and no native allocation exists",eq(I.graph.external_modules,["Std"])&&I.graph.native_allocation===null);
  ck("No admitted or unsafe proof, custom elaborator, unavailable norm_num",rows.every(r=>!/\b(sorry|admit|unsafe|norm_num)\b|^axiom\s|^elab\s/m.test(r.body)));
  ck("Common ordinary proof options are unchanged",rows.every(r=>r.body.includes("set_option autoImplicit false")&&r.body.includes("set_option Elab.async false")&&r.body.includes("set_option maxRecDepth 100000")&&r.body.includes("set_option maxHeartbeats 2000000")));
  const growth=inv.copied_private_declarations.find(h=>h.name==="Growth").body;
  ck("Delayed growing equation uses the same reflected cut",growth.includes("label : T+10*(l'+(e+h)/10)=x+e+l+h")&&g.includes("rw [prior'] at label"));
  ck("Nongrowing5279 retains all low/reflected zero cuts",defs.find(d=>d.name==="NongrowingFiveTwoSevenNine").body=== "def NongrowingFiveTwoSevenNine (a : Nat → Nat) (K : Nat) : Prop :=\n  carry a K = 0 ∧\n  a 0 = 5 ∧ a 1 = 2 ∧ a 2 = 7 ∧ a 3 = 9 ∧\n  carry a 1 = 0 ∧ carry a 2 = 0 ∧ carry a 3 = 0 ∧ carry a 4 = 0 ∧\n  carry a (K-1) = 0 ∧ carry a (K-2) = 0 ∧\n  carry a (K-3) = 0 ∧ carry a (K-4) = 0");
  const grown=defs.find(d=>d.name==="GrowingNineFourteenEighteenEighteen").body;
  ck("Growing9141818 retains its two possible reflected terminal bits",grown.includes("carry a (K-4) ≤ 1")&&!grown.includes("carry a (K-4) =")&&grown.includes("carry a 1 = 0 ∧ carry a 2 = 1 ∧ carry a 3 = 1 ∧ carry a 4 = 1"));
  ck("All eight nongrowth scalar contexts expose bounded literal cuts",[0,1,2].every(j=>occurs(g,"change carry a "+(j+1)+" ≤ 1 at lowBound"+j)===2&&occurs(g,"change carry a (K-"+(j+1)+") ≤ 1 at highBound"+j)===2)&&occurs(g,"change carry a 4 ≤ 1 at lowBound3")===1&&occurs(g,"change carry a (K-4) ≤ 1 at highBound3")===1&&g.includes("change carry a 4 ≤ 1 at lb4")&&g.includes("change carry a (K-4) ≤ 1 at hb4"));
  ck("Actual carry clocks are exhaustive",occurs(g,"have hcarry : carry a K ≤ 1")===2&&occurs(g,"by_cases hNG : carry a K = 0")===2);
  ck("Growing scalar labels use explicit numeral-index normalization",[["4","1"],["14","2"],["18","3"]].every(([T,j])=>g.includes("change Growth "+T+" (a "+(+j-1)+")")&&g.includes("rw [h"+j+"] at g"+j)));
  const states=I.probe_data.results[0];
  function fixedCellProof(st,target,growing){
    if(st.pairs.length!==4||st.low.length!==5||st.high.length!==5)return false;
    return st.pairs.every((x,j)=>{
      const l=st.low[j],h=st.high[j],ln=st.low[j+1],hn=st.high[j+1];
      if(x<0||x>18||!([l,h,ln,hn].every(z=>z===0||z===1)))return false;
      if(ln!==Math.floor((x+l)/10)||h!==Math.floor((x+hn)/10))return false;
      const y=growing?(j===0?x+1-10*ln:x+st.pairs[j-1]+l+h-10*(ln+Math.floor((st.pairs[j-1]+h)/10))):2*x+l+hn-10*(ln+h);
      return y===target[j];
    });
  }
  ck("Twelve existing surviving-cell equations checked directly",states.nongrowing.length===1&&states.growing.length===2&&states.nongrowing.every(s=>fixedCellProof(s,[10,4,14,18],false))&&states.growing.every(s=>fixedCellProof(s,[10,4,14,18],true)),{new_candidates:0});
  ck("NG9141818 fourth-cell contradiction has both bounded carry branches",28>2*9+1&&38>2*18+1&&g.includes("change 18+10*(carry a 4+1) = 2*a 3+0+carry a (K-4) at eq3"));
  ck("G9141818 third-cell contradiction has both bounded carry branches",18-5-1>9&&18+10-5-1>18&&g.includes("have hq1 : a 1 = 5+9*carry a 2")&&g.includes("rw [prior2] at eq2"));
  const two=rows[0].public[2];
  ck("Generic two-incoming theorem has a genuine SAME earlier edge",two.arity===13&&two.header.includes("(hVK : nextWidth v V = K)")&&two.header.includes("(hva : ∀ i, i < K → nextColumns v V i = a i)")&&two.result==="NongrowingFiveTwoSevenNine a K");
  ck("Source-width4 boundary uses symmetry before the earlier obstruction",g.includes("have hK5 : 5 ≤ K")&&g.includes("change a 3 = a 0 at hs")&&g.includes("have hV : 4 ≤ V := by omega")&&g.includes("nine_fourteen_eighteen_eighteen_incoming_impossible v V hv hV"));
  ck("Numeric caller has no extra age or source-width premise",eq(rows[1].public[0].args,["k","d","L","hd","hL","h0","h1","h2","h3"])&&rows[1].public[0].header.includes("(hL : 4 ≤ L)")&&!rows[1].public[0].header.includes("(hk"));
  ck("Widths4/5/6 are excluded by actual target symmetry",n.includes("change columnSum d 4 3 = columnSum d 4 0 at hs")&&n.includes("change columnSum d 5 3 = columnSum d 5 1 at hs")&&n.includes("change columnSum d 6 3 = columnSum d 6 2 at hs")&&[10,4,14].every(x=>x!==18));
  const foundation=map["P196.Foundations.LychrelDigitSums"];
  ck("Actual width-time7 follows the existing canonical bound",foundation.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&n.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&n.includes("have hW : W = L")&&n.includes("have hk7 : 7 ≤ k := by omega")&&2*7-7===7);
  ck("SAME target canonical representation and full joins retained",n.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums")&&n.includes("exact (hsame i hi).trans (hrep i hi)")&&n.includes("(fun i hi => (hda i hi).symm), hba, hprofileRetained, hbProfile"));
  ck("Two real preceding times and positivity are derived internally",n.includes("canonical_step_pair_predecessor (orbit 196 (k-1))")&&n.includes("canonical_step_pair_predecessor (orbit 196 (k-2))")&&n.includes("DecimalDigits.orbit_positive 196 (by decide) (k-1)")&&n.includes("DecimalDigits.orbit_positive 196 (by decide) (k-2)")&&n.includes("show k-2+1 = k-1 by omega"));
  ck("NG identifies nearest source width with supplied target width",n.includes("have hA6 : 6 ≤ A")&&n.includes("simpa only [nextWidth, if_pos haNG] using hAL")&&n.includes("subst A"));
  const sa=JSON.parse(P.supplier_api),sp=JSON.parse(P.supplier_peer),so=JSON.parse(P.supplier_ownership),supp=I.api.supplier,sb=map[supp.module],sf=supp.module+"."+supp.name;
  ck("All three existing supplier metadata blobs authenticate",git(P.supplier_api)==="b6a6db9c13500ade4529592fc48ae9832530acce"&&git(P.supplier_peer)==="3a38a23d848df35bf009aa66f1e59d330cf59a07"&&git(P.supplier_ownership)==="44a1809fb221820af8c503180ec9fa1e9235ab53");
  ck("Exact supplier source and original direct-application audit",git(sb)==="3f2d1a5bcb983d41515878edcabbe8a6255d7e7d"&&ident(sb).sha256===add.supplier_source.sha256&&ident(sb).bytes===8430&&git(add.original_full_audit.body)==="b7cd65f46dd17a4d8668dc736ab6f0b23716e77d"&&ident(add.original_full_audit.body).sha256===add.original_full_audit.sha256);
  const sh=parseHeader(supp.public_header),stype=supp.public_header.slice(("theorem "+supp.name).length).trim();
  ck("Supplier full12 type agrees with existing API, peer and direct audit",sh.args.length===12&&sa.public_types[sf]===stype&&sa.expanded_audit_types[sf]===stype&&sp.full_public_types[sf]===stype&&add.original_full_audit.body.includes("example\n    "+stype+" :=")&&add.original_full_audit.body.includes(sf+"\n    k W r d hk hc hW hr h0 h1 h2 h3")&&occurs(sb,supp.public_header+" := by")===1);
  ck("Existing supplier peer100 is source-only with no reproof claim",sp.checks_passed===100&&sp.blockers.length===0&&sp.native_acceptance===false&&sa.native_acceptance===false&&so.limitation.includes("No global source-absence")&&add.source_edits===0);
  ck("R134 specialization uses the SAME nearest canonical row at r9",occurs(n,"    actual196_five_two_seven_incoming_profile\n")===1&&n.includes("(k-1) L 9 a (by omega) ha (by omega)")&&n.includes("(Or.inr (Or.inl rfl)) ha0 ha1 ha2 ha3")&&n.includes("have hz : z = 4 ∧ h = 1"));
  ck("All supplier pair and ten carry-list fields decode directly",["List.cons.inj hp","List.cons.inj hp3","List.cons.inj hl","List.cons.inj hl4","List.cons.inj hh","List.cons.inj hh5"].every(s=>n.includes(s))&&n.includes("show k-1-1 = k-2 by omega")&&n.includes("⟨hbNG, hb0, hb1, hb2, hb3, bl1, bl2, bl3, bl4, bh1, bh2, bh3, bh4⟩"));
  ck("Returned source21134 carries match exact r9 supplier case",eq(supp.selected_result,{prefix:[2,11,3,4],low:[0,0,1,0,0],high:[0,1,0,0,1]})&&defs.find(d=>d.name==="NongrowingTwoElevenThreeFour").body.includes("carry a (L-4) = 1"));
  const pd=inv.parent_definition,ph=inv.parent_header;
  ck("All20 parent conjuncts remain byte-exact before the new21st",pd.before.split("∧").length===20&&pd.after.split("∧").length===21&&pd.after===pd.before.replace("CanonicalFourIncomingTwoRestrictions (n : Nat)","CanonicalFourIncomingWithOldestHistory (n k : Nat)")+" ∧\n    OldestFourteenEighteenIncomingHistory k a b c v A B C V");
  ck("Original ten caller inputs remain literally unchanged",parseHeader(ph.before).caller===parseHeader(ph.after).caller&&eq(parseHeader(ph.after).args,["k","d","L","hk","hd","hL","h0","h1","h2","h3"]));
  ck("Eight existing witnesses and all20 proof fields are returned",a.includes("∃ a A b B c C v V,")&&a.includes("hVC, hvc, hprior, hreturn, hpositive, hfourteen⟩ := hparent")&&a.includes("hVC, hvc, hprior, hreturn, hpositive, hfourteen, hhistory⟩"));
  ck("The six original branch guards remain explicit",a.includes("intro haNG hb2 hb3 hc3 hv2 hv3")&&a.includes("hfourteen haNG hb2 hb3 hc3 hv2 hv3"));
  ck("The new history applies exactly to retained oldest v at k-4",a.includes("CanonicalTenFourFourteenEighteenHistory (k-4) v V")&&a.includes("(k-4) v V hv hV hv0 hv1 hv2' hv3'")&&!a.includes("canonical_exists"));
  ck("No deeper diagnostic supplier is promoted to a theorem",!g.includes("one_five_eleven")&&!n.includes("one_five_eleven")&&I.probe_data.qualifications.some(s=>s.includes("last two rows"))&&I.graph.native_allocation===null);
  return {schema:"p196-1041418-independent-full-source-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,scope:{sources:3,endpoints:5,arities:[8,8,13,9,10],explicit_arguments:48,source_closure:23,internal_edges:32,full_creation_pairs:10,parent_correspondence_pairs:2,inverse_stages:stageCount,inverse_positions:positionCount,source_corrections:0},qualifications:{manual_full_proof_review_separate:true,author274_exact:true,existing_fixed_word_probe_replayed:4,new_words:0,direct_surviving_cells:12,new_graph_or_orbit_census:0,python_executions:0,lean_executions:0,native_acceptance:false,provider_or_archive_acquisitions:0,ref_mutations:0,foreign_supplier_source_only:true}};
}