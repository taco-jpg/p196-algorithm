function checkZeroSixteenFifth433(I,U) {
  const observations=[],bodies=[];
  const check=(name,pass,detail)=>observations.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const get=r=>I.pool[I.roles[r]].body;
  const obj=r=>JSON.parse(get(r));
  const id=b=>U.rawIdentity(U.utf8Encode(b));
  const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  function decl(s,n,priv=true) {
    const m=(priv?"private theorem ":"theorem ")+n,p=s.indexOf(m);
    if(p<0)throw Error("missing declaration "+n);
    const e=["\nprivate theorem ","\ntheorem ","\n#print axioms ","\nend "].map(x=>s.indexOf(x,p+m.length)).filter(x=>x>=0);
    return s.slice(p,e.length?Math.min(...e):s.length).trim();
  }
  function pub(s,n) {
    const d=decl(s,n,false),a=("theorem "+n).length,c=d.indexOf(" :\n",a),p=d.indexOf(" := by\n",c+4);
    if(c<0||p<0)throw Error("public type delimiter");
    return {header:d.slice(a,c).trim(),type:d.slice(c+4,p).trim(),proof:d.slice(p+" := by\n".length).trim()};
  }
  function auditParts(s) {
    return s.split("\nexample\n").slice(1).map(x=>{
      x=x.split("\n#print axioms ")[0].trim();
      const c=x.indexOf(" :\n"),p=x.indexOf(" := by\n",c+4);
      if(c<0||p<0)throw Error("audit type delimiter");
      return {header:x.slice(0,c).trim(),type:x.slice(c+4,p).trim(),proof:x.slice(p+" := by\n".length).trim()};
    });
  }
  const s=get("source"),a=get("audit"),parent=get("parent_source"),donor=get("donor_source");
  const P=pub(s,I.endpoint),Q=pub(parent,"global_not_nine_three_nongrowing_zero_sixteen_continuation"),A=auditParts(a);
  const C=obj("working_construction"),M=obj("manual"),Map=obj("operand_map"),Inv=obj("inverse"),F=obj("first_complete"),H=obj("history");
  const actual=decl(s,"actual_fifth_profile"),incoming=decl(s,"incoming_fifth_phases"),ray=decl(s,"incoming_seven_reflected_one");
  for(const [sha,v] of Object.entries(I.pool)) {
    const r=id(v.body);bodies.push({git_blob:sha,record:r,pass:sha===r.computed_git_blob&&eq(r,v.record)});
  }
  check("all complete direct bodies authenticate",bodies.every(x=>x.pass),{bodies:bodies.length});
  check("selected source and audit exact",I.roles.source==="318277c2b0df41794595c650d2081c611630a982"&&I.roles.audit==="de51762d0b2bb7862e322dd9a05699f00d35318b");
  check("first complete pair unchanged",F.source.body===s&&F.audit.body===a&&eq(id(s),F.source.record)&&eq(id(a),F.audit.record));
  check("original8 header literal",P.header===I.original_header&&P.header===Q.header);
  check("whole parent result literal",Q.type===I.whole_parent_type.trim()&&P.type.includes(I.whole_parent_type.trim()));
  check("whole new public type literal",P.type===I.complete_type.trim());
  check("same returned selectors and result",P.type.endsWith((I.returned_selectors+I.new_result).trim()));
  check("exact parent call and first conjunct",P.proof.includes("have hParent := global_not_nine_three_nongrowing_zero_sixteen_continuation\n    t ell W d e g hCommon hK3")&&P.proof.includes("refine ⟨hParent,?_⟩"));
  check("same ordered consequence operands",P.proof.includes("intro p L hHistory hEleven hcU hcT hcR hGZero hGSixteen")&&P.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hGZero hGSixteen"));
  check("public proof solver-free",!/\b(omega|native_decide|decide|simp|simpa|unfold)\b/.test(P.proof));
  check("full8 audit type and call",A.length===3&&A[0].header===P.header&&A[0].type===P.type&&A[0].proof==="exact "+I.endpoint+" t ell W d e g hCommon hK3");
  check("full16 audit leaves G2sixteen arrow",A[1].header===(I.original_header+"\n"+I.audit_extra16).trim()&&A[1].type===("columnSum g W 2=16 →\n"+I.new_result).trim()&&A[1].proof==="exact ("+I.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hGZero");
  check("full17 audit binds last selection",A[2].header===(I.original_header+"\n"+I.audit_extra16+"\n    (hGSixteen : columnSum g W 2=16)").trim()&&A[2].type===I.new_result.trim()&&A[2].proof==="exact ("+I.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hGZero hGSixteen");
  check("audit imports selected module and prints axioms",a.startsWith("import "+I.module+"\n")&&a.includes("#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenFifthProfile."+I.endpoint));
  check("ten literal donor declarations",C.copies.length===10&&C.copies.every(c=>c.body.trim()===decl(s,c.name)&&c.body.trim()===decl(donor,c.name)&&c.donor.computed_git_blob===I.roles.donor_source));
  const counts=M.scalar_assessments.map(x=>{
    const d=decl(s,x.name),header=d.slice(0,d.indexOf(" := by\n"));
    let n=0;for(const b of header.matchAll(/\(([^()]*) : Nat\)/g))n+=b[1].trim().split(/\s+/).length;
    return {name:x.name,Nat_values:n,assessment_present:typeof x.assessment==="string"&&x.assessment.trim()!==""};
  });
  check("fourteen scalar assessments max5Nat",counts.length===14&&counts.every(x=>x.Nat_values<=5&&x.assessment_present),counts);
  check("seven-value row assemblies solver-free",["fifth_raw_rows","fifth_filter_rows"].every(n=>!/\bomega\b/.test(decl(s,n))));
  check("sixteen manual source topics",M.topics.length===16&&M.topics.every(x=>x.topic&&x.finding));
  check("growing equation uses current low",decl(s,"growing_balance").includes("q i + q (i - 1) + carry q i + backCarry q L i"));
  check("matched base8 normalized balance",incoming.includes("(hPrevious : A 4=8+9*backCarry A N 4)")&&incoming.includes("(hLow : carry A 5=backCarry A N 4)")&&decl(s,"fifth_cancel").includes("x+10*c=a+8+b"));
  check("lower7 uses ordinary lower and bit",decl(s,"fifth_lower").includes("(hh : h≤1) (hl : 10*c≤a+h)")&&decl(s,"fifth_lower").includes("7≤x"));
  check("seven exact phase",decl(s,"fifth_seven").includes("a=9 ∧ c=1 ∧ b=0 ∧ h=1 ∧ n=0")&&I.new_result.includes("A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧\n        backCarry A N 5=0 ∧ backCarry A N 6=0"));
  check("eight zero-offset freedom retained",decl(s,"fifth_eight").includes("(a=0 ∧ c=0 ∧ b=0) ∨")&&decl(s,"fifth_eight").includes("(a=9 ∧ c=1 ∧ b=1 ∧ h=1 ∧ n=1)")&&I.new_result.includes("(A 5=0 ∧ carry A 6=0 ∧ backCarry A N 5=0) ∨"));
  check("exact positive offset1 call at5",incoming.includes("A N 5 8 1 (backCarry A N 4) hA ⟨by decide,by omega⟩ hGrow\n      hPrevious hLow rfl (hOutput.trans hNine) ⟨by decide,by decide⟩")&&get("offset_source").includes("theorem physical_matched_growing_offset"));
  check("transport corrected before publication",I.new_result.includes("A 5=1+9*backCarry A N 5")&&!s.includes("A 5=5+9*backCarry A N 5")&&!s.includes("hA.4.4.1")&&C.transport.precomplete_transport_correction.before&&C.transport.precomplete_transport_correction.after);
  check("ray exact fourteen operands and full finite map",ray.includes("(hMap : ∀ m, m<N+1 → nextColumns A N m=U m)")&&ray.includes("A U N 6 hA hU (by omega) hGrow hMap hANine hUNine\n        hLow6 hBack6 hZero"));
  check("ray and offset accepted receipts included",get("ray_admission").includes("ad3d3555417ceeebee040853d685087109029643")&&get("offset_admission").includes("915632d984e9d9d1b0cc9ec3d93acb56a58064be"));
  check("same parent witness and derived room",actual.includes("⟨a,N,ha,hWidth,hGrow,hActualMap")&&actual.includes("have hL := hHistory.2.1")&&actual.includes("have hN : 7≤N := by omega"));
  check("whole incoming map transported with N+1=L",actual.includes("have hUNext : Admissible (N+1) U := by\n      rw [hWidth]\n      exact hU")&&actual.includes("exact hActualMap m (by omega)"));
  check("three same physical emissions",actual.includes("nongrowing_eq U L 5 hU (by omega) hcU")&&actual.includes("nongrowing_eq (T U L) L 5 hT (by omega) hcT")&&actual.includes("nongrowing_eq (R U L) L 5 hR (by omega) hcR"));
  check("same Q-to-G history map",actual.includes("hHistory.2.2.2.1 m")&&actual.includes("rw [hQMap 5 (by omega),hCR5,Nat.add_zero] at he"));
  check("four correlated rows and U8 tail restrictions",I.new_result.includes("G 5=4+2*k+j ∧ h=1")&&I.new_result.includes("G 5=8+2*k+j ∧ h=0 ∧ 1≤k+j")&&I.new_result.includes("G 5=12+2*k+j ∧ h=1 ∧ 1≤k+j")&&I.new_result.includes("G 5=9 ∧ h=0 ∧ k=1 ∧ j=1"));
  check("following bit bounds and low recursions",I.new_result.includes("h≤1 ∧ k≤1 ∧ j≤1")&&I.new_result.includes("carry U 6=(U 5+1)/10 ∧ carry (T U L) 6=T U L 5/10 ∧\n      carry (R U L) 6=R U L 5/10"));
  check("both parent phases yield backG4=backG5",actual.includes("rcases hEPhases with ⟨_,_,_,hb4,hb5,_,_⟩ | ⟨_,_,_,hb4,hb5,_,_⟩")&&actual.includes("exact hb4.trans hb5.symm"));
  check("literal width orientation and G-to-E map",get("entry").includes("incoming_width : W + 1 = L")&&actual.includes("hFull.previous.original.entry.incoming_width")&&actual.includes("hFull.previous.original.entry.incoming_columns m (by omega)"));
  check("existing E profile directly projected",actual.includes("have hx := hProfile.three (by rfl) 5 (by omega)")&&actual.includes("exact ⟨hx.2.2.1,hx.2.2.2.2.2⟩"));
  check("current fifth G-to-E equation",I.new_result.includes("E 5+10*(carry G 6+backCarry G W 5)=G 5+10+backCarry G W 5")&&actual.includes("rw [hGE 5 (by omega),hG4,hCG5,hBackJoin] at hRawG"));
  check("both G9 E phases literal",I.new_result.includes("(G 5=9 ∧ ((E 5=9 ∧ backCarry G W 5=0) ∨\n        (E 5=0 ∧ backCarry G W 5=1)))"));
  check("G exclusions and exact E finite set",I.new_result.includes("4≤G 5 ∧ G 5≤15 ∧ G 5≠8 ∧ G 5≠12")&&I.new_result.endsWith("(E 5=0 ∨ E 5=1 ∨ E 5=2 ∨ E 5=4 ∨ E 5=5 ∨ E 5=6 ∨ E 5=9 ∨\n        E 5=14 ∨ E 5=15 ∨ E 5=16 ∨ E 5=17)"));
  check("map matches complete headers and conclusion",Map.original_header===I.original_header&&Map.whole_parent_type===I.whole_parent_type&&Map.full_result===I.new_result&&Map.returned_selector_prefix===I.returned_selectors);
  check("no new caller guard or room",Map.no_new_caller_guard===true&&Map.no_new_caller_width===true&&P.header===Q.header);
  let inverseOK=true;
  for(const p of Inv.pairs) {
    const before=Inv.pool[p.before.computed_git_blob],after=Inv.pool[p.after.computed_git_blob];
    if(!before||!after){inverseOK=false;continue;}
    function apply(text,stages) {
      for(const st of stages) {
        const r=U.utf8Encode(text),d=U.utf8Encode(st.delete),a=U.utf8Encode(st.insert);
        if(U.utf8Decode(r.slice(st.at_utf8,st.at_utf8+d.length))!==st.delete)throw Error("inverse deleted bytes");
        const out=new Uint8Array(r.length-d.length+a.length);
        out.set(r.slice(0,st.at_utf8));out.set(a,st.at_utf8);out.set(r.slice(st.at_utf8+d.length),st.at_utf8+a.length);
        text=U.utf8Decode(out);
      }
      return text;
    }
    const f=apply(before.body,p.stages),r=apply(after.body,p.reverse);
    inverseOK=inverseOK&&f===after.body&&r===before.body&&eq(id(f),p.after)&&eq(id(r),p.before);
  }
  check("complete inverse2/2/2/3 both directions",inverseOK&&Inv.counts.pairs===2&&Inv.counts.stages===2&&Inv.counts.positions===2&&Inv.counts.complete_bodies===3);
  check("working construction identities and history",eq(C.selected_source,id(s))&&eq(C.selected_audit,id(a))&&H.selected_changes_after_first_complete===0&&H.source_comparisons_before_intent===0);
  check("closed parent and donor peer identities",I.roles.parent_peer_review==="870e93916647ca05f0ad4b9f2f511d4dc81e0790"&&I.roles.donor_peer_review==="3fab8560953d9d82680c19abb83a4ba66519aeb6");
  const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no placeholders or new induction provider",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code)&&!code.includes("Nat.find")&&!code.includes("Nat.strongRecOn"));
  check("source-only counters preserved",I.native===0&&I.finite_enumeration===0&&I.ancestor_gate_replay===0&&M.public_solver_invocations===0);
  return {schema:"p196.zero-sixteen-fifth.author-comparison.v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,body_observations:bodies,source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record,native:0,finite_enumeration:0,ancestor_gate_replay:0};
}
