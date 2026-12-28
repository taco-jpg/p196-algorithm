function checkG1NineSevenSource437(I,U) {
  "use strict";
  const checks=[];
  const c=(name,ok,detail)=>checks.push({name,pass:ok===true,...(detail===undefined?{}:{detail})});
  const norm=s=>s.replace(/\s+/g,"");
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=b=>U.rawIdentity(U.utf8Encode(b,33554432));
  const get=role=>{const id=I.roles[role];if(!id||!I.pool[id])throw Error("Missing complete role "+role);return I.pool[id];};
  const start=Date.now();
  let error=null;
  try {
    c("fixed input schema",I.schema==="P196_G1_NINE_SEVEN_COMPLETE_SOURCE_INPUT_437_V1");
    c("whole direct pool size",Object.keys(I.pool).length===36);
    for(const [git,w] of Object.entries(I.pool))c("whole body "+git,equal(identity(w.body),w.record)&&git===w.record.computed_git_blob);
    c("all role references resolve",Object.values(I.roles).every(id=>!!I.pool[id]));
    c("inventory is lossless",I.inventory.length===Object.keys(I.pool).length&&I.inventory.every(x=>equal(x.record,I.pool[x.git].record)));
    const S=get("source"),A=get("audit"),F=JSON.parse(get("first_complete").body);
    const M=JSON.parse(get("operand_map").body),V=JSON.parse(get("creation_inverse").body);
    const D=JSON.parse(get("donor_provenance").body),L=JSON.parse(get("manual_ledger").body);
    const H=JSON.parse(get("preparation_packet").body),C=JSON.parse(get("namespace_correction").body);
    const P=Function("function parseDH16Declaration(body,name){\n const re=new RegExp(\"^(?:private )?(?:theorem|def) \"+name+\"\\\\b\",\"m\"),m=re.exec(body);if(!m)throw Error(\"Missing declaration \"+name);\n const cut=body.indexOf(\":= by\",m.index+m[0].length);if(cut<0)throw Error(\"Missing proof \"+name);\n const type=body.slice(m.index+m[0].length,cut).trim();let dep=0,sep=-1;\n for(let j=0;j<type.length;j++){if(\"([{\".includes(type[j]))dep++;if(\")]}\".includes(type[j]))dep--;if(type[j]===\":\"&&dep===0){sep=j;break}}\n if(sep<0)throw Error(\"Missing result \"+name);const header=type.slice(0,sep).trim(),result=type.slice(sep+1).trim();const args=[];\n for(let j=0;j<header.length;j++){if(header[j]!==\"(\")continue;let d=1,k=j+1;for(;k<header.length&&d;k++){if(header[k]===\"(\")d++;if(header[k]===\")\")d--;}const g=header.slice(j+1,k-1);args.push(...g.slice(0,g.indexOf(\":\")).trim().split(/\\s+/));j=k-1;}\n let end=body.slice(cut+2).search(/^(?:private (?:theorem|def) |theorem |example\\b|#print\\b|end\\b|\\/-)/m);end=end<0?body.length:cut+2+end;\n return{name,type,header,result,args,proof:body.slice(cut+2,end).trim(),declaration:body.slice(m.index,end).trim()};\n}"+";return parseDH16Declaration;")();
    const pub=P(S.body,I.endpoint),parent=P(get("original_parent").body,"global_not_nine_earlier_history");
    const args=["t","ell","W","d","e","g","hCommon","hK3"];
    c("literal original8 caller",equal(pub.args,args)&&pub.header===parent.header);
    c("whole original parent first conjunct",norm(pub.result).startsWith(norm("("+parent.result+") ∧")));
    c("one original parent application",(pub.proof.match(/\bglobal_not_nine_earlier_history\b/g)||[]).length===1&&pub.proof.includes("global_not_nine_earlier_history t ell W d e g hCommon hK3"));
    c("fixed namespace",S.body.includes("namespace "+I.namespace)&&S.body.includes("end "+I.namespace));
    c("required ScalarSupport namespace",S.body.includes("open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport\n"));
    c("FirstComplete selects exact source and audit",equal(F.source.record,S.record)&&F.source.body===S.body&&equal(F.audit.record,A.record)&&F.audit.body===A.body);
    c("operand map source and audit pins",equal(M.source,S.record)&&equal(M.audit,A.record));
    c("source-only labels",S.body.includes("SOURCE_ONLY_UNCOMPILED")&&I.status==="SOURCE_ONLY_UNCOMPILED");
    let ai=0;
    const named=A.body.replace(/^example\b/gm,()=>"theorem audit_"+ai++);
    const a0=P(named,"audit_0"),a1=P(named,"audit_1");
    c("exact two complete imported audits",ai===2);
    c("full8 audit header",equal(a0.args,args)&&a0.header===parent.header);
    c("full8 audit result",norm(a0.result)===norm(pub.result));
    c("full8 imported application",norm(a0.proof)===norm("by exact "+I.namespace+"."+I.endpoint+" t ell W d e g hCommon hK3"));
    c("full17 audit binders",equal(a1.args,args.concat(["p","L","hHistory","hEleven","hcU","hcT","hcR","hGNine","hUSeven"])));
    c("full17 complete payload",norm(a1.result)===norm(M.complete_payload));
    c("full17 complete application",norm(a1.proof)===norm("by exact ("+I.namespace+"."+I.endpoint+" t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR hGNine hUSeven"));
    c("exact imported axiom query",A.body.includes("#print axioms "+I.namespace+"."+I.endpoint));
    c("no source axiom-query claim",!S.body.includes("#print axioms"));
    c("manual topics complete",L.topics.length===15&&L.topics.every(x=>x.status==="PASS_MANUAL_SOURCE"));
    c("manual helper assessments complete",L.new_helper_assessments.length===13&&L.new_helper_assessments.every(x=>x.status==="PASS_MANUAL_SOURCE"));
    c("21 literal private copies",D.exact_declarations.length===21);
    for(const d of D.exact_declarations){
      const donor=Object.values(D.complete_donors).find(w=>w.record.computed_git_blob===d.donor.computed_git_blob);
      c("literal copied "+d.name,!!donor&&P(donor.body,d.name).declaration===d.body&&P(S.body,d.name).declaration===d.body);
    }
    c("two explicit private adaptations",D.adapted_declarations.length===2);
    for(const d of D.adapted_declarations){
      let out=d.before;let unique=true;
      for(const span of d.spans){const at=out.indexOf(span.before);unique=unique&&at>=0&&out.indexOf(span.before,at+1)<0;if(at<0)throw Error("Missing adaptation span");out=out.slice(0,at)+span.after+out.slice(at+span.before.length);}
      c("exact adaptation "+d.name,unique&&out===d.after&&P(S.body,d.name).declaration===d.after);
    }
    const fd=P(S.body,"first_guarded_departure"),oldfd=P(get("guarded_donor_source").body,"first_guarded_departure");
    c("only j-lower-bound private change",fd.declaration===oldfd.declaration.replace("(hj : 3≤j)","(hj : 2≤j)"));
    c("finite proof body unchanged",fd.proof===oldfd.proof);
    c("q>=3 dependent inlet retained",P(S.body,"zero_reflection_prefix").header.includes("(hq : 3≤q)")&&fd.proof.includes("zero_reflection_prefix E V W q"));
    c("j2 exact actual application",pub.proof.includes("first_guarded_departure G E V W 2 hG hE hV hGG hENG hGE hEV"));
    c("existing higher-E witness retained",pub.proof.includes("hp.earlier_high 0 (by decide)"));
    const newNames=L.new_helper_assessments.map(x=>x.name);
    c("new private declarations present",newNames.every(n=>S.body.includes("private theorem "+n)));
    const scalarNames=newNames.filter(n=>n!=="incoming_seven_second_match");
    const natCounts=scalarNames.map(n=>[...P(S.body,n).header.matchAll(/\(([^:()]+)\s*:\s*Nat\s*\)/g)].reduce((sum,m)=>sum+m[1].trim().split(/\s+/).length,0));
    c("12 new scalar helpers maximum5 Nat",scalarNames.length===12&&Math.max(...natCounts)===5&&natCounts.every(n=>n<=5));
    c("new bodies introduce no induction",newNames.every(n=>!/\binduction\b/.test(P(S.body,n).proof))&&!/\binduction\b/.test(pub.proof));
    c("no unchecked proof placeholders",[pub,...[...S.body.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>P(S.body,m[1]))].every(d=>!/\b(sorry|admit|axiom|unsafe)\b/.test(d.proof)));
    const match1=P(S.body,"incoming_one_seven_match"),match2=P(S.body,"incoming_seven_second_match");
    c("two admitted offset calls only",(S.body.match(/GrowingMatchedOffset\.physical_matched_growing_offset/g)||[]).length===2);
    c("first SAME offset6 call",match1.proof.includes("a N 1 1 6 1 ha")&&match1.result.includes("a 1=6+9*backCarry a N 1"));
    c("second SAME offset x-6 call",match2.proof.includes("a N 2 6 (x-6) (backCarry a N 1) ha")&&match2.header.includes("(hValues : x=7 ∨ x=8 ∨ x=9)"));
    c("full14 operand maps",M.incoming.calls.length===2&&M.incoming.calls.every(x=>x.arguments.length===14));
    c("exact t-7 canonical predecessor",pub.proof.includes("numeric196_width_bounds (t-7)")&&pub.proof.includes("show t-7+1=t-6 by omega")&&pub.result.includes("Canonical (orbit 196 (t-7)) a N"));
    c("correct actual width orientation",pub.proof.includes("have hWidthGrow : L=N+1")&&pub.proof.includes("using hNL.symm"));
    c("SAME active-range input map",pub.proof.includes("hRep k (by omega)).symm.trans (hSame k (by omega)")&&pub.result.includes("k<L → nextColumns (columnSum a N) N k=u k"));
    c("support exact selected row",equal(M.support.selected_tuple,[7,14,9,9,0,1,1])&&P(S.body,"scalar_support_seven").header.includes("Support 7 b c 9 h k j"));
    c("ordinary column2 tuple",equal(M.support.ordinary_at2,[0,1,0])&&pub.result.includes("carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=0"));
    c("reflected column2 tuple",equal(M.support.reflected_at2,[0,1,1])&&pub.result.includes("carry u (L-2)=0 ∧ carry (T u L) (L-2)=1"));
    c("physical third-column supplier",pub.proof.includes("third_column_data u L hu (by omega) hcU hcT hcR hQEleven"));
    c("current T ordinary inlet1 retained",pub.proof.includes("(T u L 2+1)%10+")&&P(S.body,"scalar_middle_lower").header.includes("r=(y+1)%10+(y+k)%10"));
    c("U2 values explicit",equal(M.third.u_values,[7,8,9])&&pub.result.includes("(u 2=7 ∨ u 2=8 ∨ u 2=9)"));
    c("two complete third profiles",M.third.g_nine_profiles.length===2&&equal(M.third.g_nine_profiles[0],{u:7,t:14,r:9,ordinary3:[0,1,0],reflected3:[0,0,1]})&&equal(M.third.g_nine_profiles[1],{u:8,t:16,r:14,ordinary3:[0,1,1],reflected3:[0,1,1]}));
    c("immediate branch retains13 values",equal(M.immediate_values,[0,1,2,4,5,6,7,10,11,13,14,15,16])&&P(S.body,"scalar_immediate_zero").header.includes("e≠13")&&P(S.body,"scalar_immediate_one").header.includes("e≠8"));
    c("immediate branch separate from q>=3",pub.proof.includes("by_cases hGTwo : G 2=9")&&pub.proof.includes("refine Or.inl ⟨hGTwo,?_⟩"));
    c("original E nongrowth and width",pub.proof.includes("run.literal_carries t ell 3 d e")&&pub.proof.includes("have hWidthE := hFull.previous.original.entry.incoming_width"));
    c("guard exact next reflected index",pub.proof.includes("ell-1-k=ell-(k+1)")&&pub.proof.includes("backCarry E (W+1) (k+1)"));
    c("all-column source profile only",pub.proof.includes("hp.three (by rfl)")&&!pub.header.includes("Guard")&&!pub.header.includes("Room"));
    c("uniform half-width result",pub.result.includes("2<q ∧ 2*q+1≤L ∧ G q≠9"));
    c("later reflected-one G18 retained",pub.result.includes("G q=15 ∨ G q=16 ∨ G q=18"));
    c("canonical A both matched phases retained",pub.result.includes("columnSum a N 1=6+9*backCarry")&&pub.result.includes("columnSum a N 2=(u 2-6)+9*backCarry"));
    c("creation inverse counts",equal(V.counts,{pairs:2,stages:3,positions:3,complete_bodies:4}));
    c("all four complete inverse bodies",Object.keys(V.body_pool).length===4&&Object.entries(V.body_pool).every(([git,w])=>git===w.record.computed_git_blob&&equal(identity(w.body),w.record)));
    for(const pair of V.pairs){
      let body=V.body_pool[pair.before.computed_git_blob].body;
      let forward=true;
      for(const stage of pair.stages){
        forward=forward&&identity(body).computed_git_blob===stage.before;
        for(const span of stage.spans){forward=forward&&body.slice(span.at,span.at+span.before.length)===span.before;body=body.slice(0,span.at)+span.after+body.slice(span.at+span.before.length);}
        forward=forward&&identity(body).computed_git_blob===stage.after;
      }
      c("forward creation "+pair.role,forward&&equal(identity(body),pair.after));
      let reverse=true;
      for(const stage of [...pair.stages].reverse()){
        reverse=reverse&&identity(body).computed_git_blob===stage.after;
        for(const span of [...stage.spans].reverse()){reverse=reverse&&body.slice(span.at,span.at+span.after.length)===span.after;body=body.slice(0,span.at)+span.before+body.slice(span.at+span.after.length);}
        reverse=reverse&&identity(body).computed_git_blob===stage.before;
      }
      c("reverse creation "+pair.role,reverse&&equal(identity(body),pair.before));
    }
    const cs=C.span;
    c("one exact namespace correction",C.complete_before.body.slice(cs.char_offset,cs.char_offset+cs.before.length)===cs.before&&C.complete_before.body.slice(0,cs.char_offset)+cs.after+C.complete_before.body.slice(cs.char_offset+cs.before.length)===C.complete_after.body);
    c("complete first-source history",H.first_source.body===C.complete_before.body&&H.first_packet.body===C.complete_first_packet.body);
    c("source correction before first comparison",H.source_comparison_dispatches===0&&C.selected_source_comparison_count===0);
    c("source and audit pins after correction",C.complete_after.body===S.body&&C.unchanged_audit.body===A.body);
    c("no native finite ancestor or ref operations",I.actions.native===0&&I.actions.finite_search===0&&I.actions.ancestor_replay===0&&I.actions.ref_mutations===0);
  } catch(e) {error=String(e&&e.stack||e);}
  const failed=checks.filter(x=>!x.pass);
  return {schema:"P196_G1_NINE_SEVEN_SOURCE_COMPARISON_437_V1",
    status:error?"ERROR":failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_UNCOMPILED",
    source:get("source").record,audit:get("audit").record,
    local_clock:{start_ms:start,end_ms:Date.now(),qualification:"JavaScript source-comparison clock only; no Lean/native timing"},
    error,failed_count:failed.length,checks,check_count:checks.length,
    actions:{native:0,finite_search:0,ancestor_replay:0,ref_mutations:0}};
}
