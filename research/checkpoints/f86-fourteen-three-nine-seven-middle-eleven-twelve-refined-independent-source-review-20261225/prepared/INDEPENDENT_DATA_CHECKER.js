function verifyRefinedSourceCore(files,H){
 const records=[];const check=(id,pass,detail)=>{records.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const json=p=>JSON.parse(files[p]);const src=files["current/Source.lean.txt"],audit=files["current/FullTypeAudit.lean.txt"];
 const B=json("current/SOURCE_BOUNDARY.json"),L=json("current/PRIVATE_COPY_LEDGER.json"),F=files["prior/Forward.lean.txt"],FR=json("prior/ForwardReview.json"),M=files["prior/Middle.lean.txt"],MR=json("prior/MiddleReview.json"),D=json("history/STATIC_TACTIC_CORRECTION.json"),old=files["history/Source3ddd.lean.txt"];
 const fp=s=>H.fingerprint(s),same=(a,b)=>H.canon(a)===H.canon(b);
 check("source.exact_current",fp(src).bytes===101039&&fp(src).sha256==="c007db0480bf4842fa03e7ef9b2c0c8046dcfc1fed8d96f4888bca1b94a44252"&&fp(src).git_blob_sha1==="0e4b8ebc88ca8b6e1b77811272b39f1ef6b88447");
 check("audit.exact_current",fp(audit).bytes===22737&&fp(audit).sha256==="a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e");
 check("source.boundary_binding",same(fp(src),B.source));check("audit.boundary_binding",same(fp(audit),B.audit));
 check("prior.forward.identity",fp(F).sha256==="867f148d966fafc7b6ff994626fea1710eb9412b999c77640d3ec0ca1691209d"&&fp(F).bytes===38796);
 check("prior.forward.genuine_review",fp(files["prior/ForwardReview.json"]).sha256==="8ce623397ea86aae53a5cb1e33baa3e6ac1c61c3ada9d9c731d04daf16d74a9e"&&FR.status==="PASS_UNCOMPILED"&&FR.candidate.commit==="33a40f0d6e29e30468052e870c3408e3ef05fc3d"&&FR.source.sha256===fp(F).sha256);
 check("prior.middle.identity",fp(M).sha256==="27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57"&&fp(M).bytes===104128);
 check("prior.middle.genuine_review",fp(files["prior/MiddleReview.json"]).sha256==="a78c2be1f1595b0e6962c2bf3c084dde4798faa8784d65f75ecd71fd8b146b4b"&&MR.status==="PASS_UNCOMPILED"&&MR.candidate.commit==="db6e4467fc313230eab2f78f0a9ac14e44dce26e"&&MR.source.sha256===fp(M).sha256);
 const expectedNames=["first_eight_coordinates","grand_width_fifteen","delayed_eleven_bound","incoming_nine_from_one","incoming_eight_from_eleven","delayed_six_fifteen","incoming_ninth_coupling","incoming_four_nine","grand_ninth_cases","grand_tenth_cases","delayed_two_eleven_bound","predecessor_four","grand_eleventh_cases","predecessor_five","predecessor_five_after_four","predecessor_four_or_thirteen","three_forces_thirteen_nine","incoming_three_seed","row_bit","row_high","row_low","row_ng","row_grow","incoming_nine_bound","incoming_eighteenth_lower","incoming_grand_twelve","actual_grand_three_frame","incoming_a_base","back_equation","growth_identity","matched_frame_balance","matched_e_step","middle_predecessor_scalar","grand_twentieth_one_lower","seven_index","actual_growing_data","middle_bad_C_scalar","middle_bad_B_scalar","middle_future_scalar","future_middle_data"];
 function declaration(text,name){const r=new RegExp("^private theorem "+name+"\\b","m").exec(text);if(!r)return null;const n=/^(?:private\s+)?(?:theorem|lemma|def)\s/m.exec(text.slice(r.index+1));return text.slice(r.index,n?r.index+1+n.index:text.length);}
 check("copies.exact_names_and_order",same(L.copies.map(x=>x.name),expectedNames));
 check("copies.exact_counts",L.copies.length===40&&L.copies.filter(x=>x.supplier==="db6e4467fc313230eab2f78f0a9ac14e44dce26e").length===34&&L.copies.filter(x=>x.supplier==="33a40f0d6e29e30468052e870c3408e3ef05fc3d").length===6);
 for(const c of L.copies){const current=declaration(src,c.name),prior=declaration(c.supplier.startsWith("db6e")?M:F,c.name);check("copy."+c.name+".whole_equal",current!==null&&current===prior);const p=current===null?{}:fp(current);check("copy."+c.name+".identity",p.bytes===c.bytes&&p.sha256===c.sha256&&p.git_blob_sha1===c.git_blob_sha1&&c.exact_current_source_copy===true);}
 const short=B.endpoint.split(".").at(-1);check("public.complete_source_type",src.includes("theorem "+short+B.complete_source_type+" := by\n"));check("public.complete_literal_type",audit.includes("example"+B.complete_literal_audit_type+" := by\n"));
 check("public.original_telescope",B.complete_source_type.startsWith(FR.public_telescope));check("public.original_boundary",B.original_binders===17&&B.original_premises===14&&B.leading_conclusion_implications===5&&B.additional_public_premises===0);
 const anchor="    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n";
 const parent=FR.complete_source_type.slice(FR.complete_source_type.indexOf(anchor)+anchor.length).trim(),parentLiteral=FR.complete_literal_audit_type.slice(FR.complete_literal_audit_type.indexOf(anchor)+anchor.length).trim();
 const tail=B.complete_source_type.slice(B.complete_source_type.indexOf(anchor)+anchor.length),literalTail=B.complete_literal_audit_type.slice(B.complete_literal_audit_type.indexOf(anchor)+anchor.length);
 check("public.whole_parent_source_conjunct",tail.startsWith("    (\n"+parent+"\n    ) ∧\n"));check("public.whole_parent_literal_conjunct",literalTail.startsWith("    (\n"+parentLiteral+"\n    ) ∧\n"));
 const def=src.slice(src.indexOf("def ElevenTwelveRefinedRows"),src.indexOf("\n\nprivate theorem first_eight_coordinates")).split(":=\n")[1];
 const expectedDef="  (u = 7 ∧ q = 2 ∧ 5 ≤ x ∧ x ≤ 7) ∨\n  (u = 7 ∧ q = 3 ∧ 7 ≤ x ∧ x ≤ 9) ∨\n  (u = 8 ∧ q = 10 ∧ x = 6) ∨\n  (u = 8 ∧ q = 11 ∧ 7 ≤ x ∧ x ≤ 9) ∨\n  (u = 8 ∧ q = 12 ∧ (x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 14))";
 check("rows.exact_five_definition",def===expectedDef);
 const call=/ElevenTwelveRefinedRows\s+\(columnSum d L 21\)\s+\(Q \(columnSum d L\) L 21\)\s+\(columnSum d L 22\)/g;
 const expansion="("+def.trimStart().replace(/\bu\b/g,"(columnSum d L 21)").replace(/\bq\b/g,"(Q (columnSum d L) L 21)").replace(/\bx\b/g,"(columnSum d L 22)")+")";
 check("audit.exact_definition_expansion",[...B.complete_source_type.matchAll(call)].length===1&&B.complete_source_type.replace(parent,parentLiteral).replace(call,expansion)===B.complete_literal_audit_type);
 check("audit.exact_endpoint_application",audit.includes("exact "+B.endpoint+" t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 check("source.sole_parent_import",src.match(/^import .+$/gm)?.length===1&&src.startsWith("import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward\n"));
 check("source.no_admission_or_axiom",!/\b(?:sorry|admit)\b|^\s*(?:axiom|constant)\s/m.test(src));check("source.no_by_contra",!/\bby_contra\b/.test(src));
 check("source.original_strict_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"].every(x=>src.includes(x)));
 let forward=old,inverse=src;check("repair.exact_three_operations",D.changes.length===3);
 for(let i=0;i<D.changes.length;i++){const x=D.changes[i];check("repair."+i+".unique_before",forward.split(x.before).length===2);forward=forward.replace(x.before,x.after);}
 for(let i=D.changes.length-1;i>=0;i--){const x=D.changes[i];check("repair."+i+".unique_after",inverse.split(x.after).length===2);inverse=inverse.replace(x.after,x.before);}
 check("repair.whole_forward",forward===src);check("repair.whole_inverse",inverse===old);check("repair.exact_old_identity",same(fp(old),D.prior_source));check("repair.exact_current_identity",same(fp(src),D.current_source));check("repair.unchanged_audit",same(fp(audit),D.audit_unchanged));
 const rows=[[7,15,10,1,0,0,1],[7,15,11,2,0,1,0],[7,15,11,3,0,1,1],[7,16,13,6,1,1,0],[7,16,13,7,1,1,1],[8,17,14,8,0,0,0],[8,17,15,10,0,1,0],[8,17,15,11,0,1,1],[8,18,16,12,1,0,0],[8,18,17,15,1,1,1]];
 const parentRows=F.slice(F.indexOf("def ElevenTwelveNextRows"),F.indexOf("\n\nprivate theorem row_bit"));
 check("scalar.exact_parent_rows",same([...parentRows.matchAll(/\(u = (\d+) ∧ v = (\d+) ∧ w = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)\)/g)].map(m=>m.slice(1).map(Number)),rows));
 const refined=(u,q,x)=>(u===7&&q===2&&x>=5&&x<=7)||(u===7&&q===3&&x>=7&&x<=9)||(u===8&&q===10&&x===6)||(u===8&&q===11&&x>=7&&x<=9)||(u===8&&q===12&&[9,10,11,12,14].includes(x));
 const ports=[],excluded=[],futurePorts=[],predecessorPorts=[],bounds=[];
 for(const [u,v,w,q,a,b,c] of rows)for(let x=u===7?5:6;x<=(u===7?14:15);x++)for(let aa=0;aa<2;aa++)for(let bb=0;bb<2;bb++)for(let cc=0;cc<2;cc++){
  const y=x%10+(x+aa)%10,z=(y+1)%10+(y+bb)%10,k=(z+1)%10+(z+cc)%10;
  const carries=a===Math.floor((x+aa)/10)&&b===Math.floor((y+bb)/10)&&c===Math.floor((z+cc)/10),future=!(q===6&&(k===1||k===2))&&!(q===10&&k===9);
  check(`scalar.${u}.${q}.${x}.${aa}${bb}${cc}`,!carries||!future||refined(u,q,x));
  if(carries){const p={q21:q,u22:x,q22:k};ports.push(p);if(!future)excluded.push(p);}
 }
 for(const [s,q]of[[6,1],[6,2],[10,9]])for(let ah=0;ah<2;ah++)for(let bh=0;bh<2;bh++)for(let ch=0;ch<2;ch++){
  const b21=(s+1)%10+(12+Math.floor((s+Math.floor((q+ah)/10))/10))%10,b22=(q+Math.floor((s+1)/10))%10+(s+Math.floor((q+ah)/10))%10;
  const c21=(b21+1)%10+(b21+Math.floor((b22+bh)/10))%10,c22=(b22+Math.floor((b21+1)/10))%10+(b22+bh)%10;
  const d21=c21%10+(c21+Math.floor((c22+ch)/10))%10,d22=(c22+Math.floor(c21/10))%10+(c22+ch)%10;
  check(`future.${s}.${q}.${ah}${bh}${ch}`,d21>9||d22>9);futurePorts.push({s,q,ah,bh,ch,b21,b22,c21,c22,D21:d21,D22:d22,contradiction:d21>9||d22>9});
 }
 for(const u of[7,8])for(let a=0;a<10;a++)for(let p=9;p<19;p++)for(let ah=0;ah<2;ah++)for(let pn=0;pn<2;pn++){
  const ph=Math.floor((p+pn)/10);
  if(Math.floor((a+ah)/10)===0&&p===(a+1)%10+9&&u===p%10+1+ph){check(`predecessor.${u}.${a}.${p}.${ah}${pn}`,a+2===u&&p===u+8);predecessorPorts.push({a,p,u,ah,ph,phNext:pn,pass:a+2===u&&p===u+8});}
 }
 for(const u of[7,8])for(let a22=0;a22<19;a22++)for(let ah=0;ah<2;ah++)for(let ph=0;ph<2;ph++){
  const a21=u-2,p21=u+8,p22=a22%10+(a21+Math.floor((a22+ah)/10))%10,x=(p22+1)%10+(p21+Math.floor((p22+ph)/10))%10;
  check(`forward.${u}.${a22}.${ah}${ph}`,x>=(u===7?5:6)&&x<=(u===7?14:15));bounds.push({u,x});
 }
 const S=json("current/SCALAR_CURRENT_REPORT.json");
 check("scalar.report_87_82",ports.length===87&&ports.length-excluded.length===82&&S.original_admissible_ports===87&&S.remaining_ports===82&&S.failed===0);
 check("scalar.exact_excluded_five",same(excluded,S.excluded_prior_ports));check("scalar.exact_future_24",same(futurePorts,S.future_forbidden_ports));
 check("scalar.exact_predecessor_8",same(predecessorPorts,S.predecessor8_ports));
 const ranges=[7,8].map(u=>{const values=[...new Set(bounds.filter(x=>x.u===u).map(x=>x.x))].sort((a,b)=>a-b);return{u21:u,min:values[0],max:values.at(-1),values};});
 check("scalar.exact_forward_ranges",same(ranges,S.precursor_ranges));
 check("scope.source_only",B.compiled===false&&B.native_acceptance===false&&B.P196==="UNDECIDED");
 return{schema:1,status:records.every(x=>x.pass)?"PASS_CURRENT_REFINED_SOURCE_DATA":"FAIL_CURRENT_REFINED_SOURCE_DATA",check_count:records.length,failed:records.filter(x=>!x.pass),records,summary:{copy_declarations:40,scalar_predicates:984,ports:87,retained_ports:82,future_forbidden_ports:24,predecessor_ports:8,forward_ports:152,Lean:0,native:0}};
}
