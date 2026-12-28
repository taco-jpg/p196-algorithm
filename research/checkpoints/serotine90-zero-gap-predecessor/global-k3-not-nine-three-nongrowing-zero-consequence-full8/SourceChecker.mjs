function checkG1ZeroOriginal8Source433(I,U){
 const checks=[]; const req=(name,pass)=>checks.push({name,pass:!!pass});
 const body=r=>I.pool[I.roles[r]].body;
 for(const [role,sha] of Object.entries(I.roles)){const x=I.pool[sha],a=U.rawIdentity(U.utf8Encode(x.body,33554432));req("whole:"+role,a.computed_git_blob===sha&&a.bytes===x.record.bytes&&a.sha256===x.record.sha256);}
 const S=body("source"),A=body("audit"),P=body("global_parent"),D=body("g1_eleven_donor");
 const name="global_not_nine_three_nongrowing_zero_consequence";
 const header=(s,n)=>{const p=s.indexOf("theorem "+n);return s.slice(p+("theorem "+n).length,s.indexOf(" := by",p));};
 const H=header(S,name),PH=header(P,"global_not_nine_earlier_history");
 req("literal-original8-frame",H.split(" :\n")[0]===PH.split(" :\n")[0]);
 req("whole-prior-result",S.includes("have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3\n  refine ⟨hOld,?_⟩"));
 req("same-eight-consequent-operands",S.includes("intro p L hHistory hEleven hcU hcT hcR hZero"));
 req("exact-returned-target",H.endsWith("columnSum g W 2≠9 ∧\n        (columnSum p L 2=10 ∨ columnSum p L 2=11)"));
 req("exact-guard-one",S.includes("(hProfile.three (by rfl) 1 (index_one_lt ell hEll3)).1"));
 req("exact-guard-two",S.includes("(hProfile.three (by rfl) 2 (index_two_lt ell hEll3)).1"));
 req("existing-entry-projection",S.includes("hfull.previous.original.entry.full.profiled")&&S.includes("hfull.previous.original.entry.incoming_width")&&S.includes("hfull.previous.original.entry.incoming_columns 2"));
 req("same-width-transport",S.includes("have hWL : W=L := hWidth.symm.trans hWidthZero"));
 req("same-map-at-two",S.includes("rw [hQMap 2 (index_two_lt L hL3)]"));
 req("physical-second-data",S.includes("second_column_data u L hu hL3 hcU hcT hcR hQEleven"));
 req("physical-third-data",S.includes("third_column_data u L hu hL3 hcU hcT hcR hQEleven"));
 req("support-reuse",S.includes("(scalar_support_iff _ _ _ _ _ _ _).mp hData"));
 req("literal-third-data",S.includes("(hd : ThirdData 7 15 10 1 0 0 x y v w h k j)"));
 req("current-carry-growing-api",S.includes("next_column_overflow_interior G W 2")&&body("foundation").includes("q i + q (i - 1) + carry q i + carry q (L - i)"));
 const at=S.indexOf("theorem "+name),publicBody=S.slice(S.indexOf(" := by",at),S.indexOf("#print axioms",at));
 req("public-solver-zero",!/\bomega\b/.test(publicBody));
 req("no-new-guard-caller",!H.split(" :\n")[0].includes("Guard"));
 req("source-placeholders-absent",!/\b(?:sorry|admit|sorryAx|native_decide)\b/.test(S));
 const ex=A.indexOf("example "),exEnd=A.indexOf(" :=\n",ex);
 req("literal-full8-audit",A.slice(ex+8,exEnd).trim()===H.trim());
 req("full16-audit-binds-zero",A.includes("(hZero : columnSum g W 1=0)"));
 req("full16-ordered-call",A.includes("t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR hZero"));
 req("two-complete-examples",(A.match(/^example /gm)||[]).length===2);
 req("exact-axiom-query",S.includes("#print axioms "+name)&&A.includes("#print axioms "+name));
 req("autoimplicit-disabled",S.includes("set_option autoImplicit false")&&A.includes("set_option autoImplicit false"));
 const helper=(s,n)=>{const p=s.indexOf("private theorem "+n+" ");if(p<0)return"";const q=s.indexOf("\nprivate theorem ",p+1);return s.slice(p,q<0?s.length:q).trim();};
 req("literal-first-emission-copy",helper(S,"scalar_first_emission")===helper(D,"scalar_first_emission"));
 const manual=JSON.parse(body("manual"));
 const found=[...S.matchAll(/^private theorem (\w+) \(([^:]+) : Nat\)/gm)].map(m=>({name:m[1],nat_values:m[2].trim().split(/\s+/).length}));
 req("complete-helper-ledger",found.length===manual.helpers.length&&found.every(x=>manual.helpers.some(y=>x.name===y.name)));
 for(const h of manual.helpers){req("declared-inputs:"+h.name,found.some(x=>x.name===h.name&&x.nat_values===h.nat_values));}
 const inv=JSON.parse(body("inverse"));
 for(const pair of inv.pairs){
  let current=inv.pool[pair.before].body;
  for(let k=0;k<pair.stages.length;k++){
   const st=pair.stages[k];let forward=current;
   for(const p of st.positions){if(forward.slice(p.offset,p.offset+p.removed.length)!==p.removed){forward=null;break;}forward=forward.slice(0,p.offset)+p.inserted+forward.slice(p.offset+p.removed.length);}
   req("inverse-forward:"+pair.role+":"+k,forward===inv.pool[st.after].body&&current===inv.pool[st.before].body);
   let back=inv.pool[st.after].body;
   for(const p of [...st.positions].reverse()){if(back.slice(p.offset,p.offset+p.inserted.length)!==p.inserted){back=null;break;}back=back.slice(0,p.offset)+p.removed+back.slice(p.offset+p.inserted.length);}
   req("inverse-reverse:"+pair.role+":"+k,back===inv.pool[st.before].body);
   current=inv.pool[st.after].body;
  }
  req("inverse-final:"+pair.role,current===body(pair.role));
 }
 return{schema:"p196-g1-zero-source-checks433-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_COMPARISON",checks,count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),native:0};
}