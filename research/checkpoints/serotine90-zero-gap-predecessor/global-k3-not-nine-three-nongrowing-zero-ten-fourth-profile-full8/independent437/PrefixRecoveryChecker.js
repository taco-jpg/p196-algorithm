function recoverZeroTenFourthPrefix437(I,U,P,X){
 const checks=[],add=(id,ok,evidence)=>checks.push({id,pass:!!ok,evidence}),norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ident=w=>{const r=U.rawIdentity(U.utf8Encode(w.body,33554432));return r.bytes===w.record.bytes&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256;};
 add("complete-author-input-identity",ident(I.author_input),I.author_input.record);
 const A=JSON.parse(I.author_input.body),E=I.expected;
 add("direct-pool-size",Object.keys(A.pool).length===26,{bodies:Object.keys(A.pool).length});
 for(const [git,w] of Object.entries(A.pool))add("direct-body:"+git,ident(w)&&git===w.record.computed_git_blob,w.record);
 add("all-role-joins",Object.values(A.roles).every(g=>A.pool[g]),{roles:Object.keys(A.roles).length,unique:new Set(Object.values(A.roles)).size});
 for(const [name,w] of Object.entries(I.author_records))add("author-record:"+name,ident(w),w.record);
 for(const [name,w] of Object.entries(I.tooling))add("tooling:"+name,ident(w),w.record);
 const s=A.pool[A.roles.source].body,a=A.pool[A.roles.audit].body,p=A.pool[A.roles.parent_source].body;
 add("selected-pins",A.roles.source==="1118cc490604a9601caaefde9c091c8ab0246f9b"&&A.roles.audit==="50119644fdf8f29dfdc651170201cc569543c6b2",{source:A.roles.source,audit:A.roles.audit});
 const d=P(s,E.public_name),parent=P(p,E.parent_name),profile=E.profile.join(" ∧ ");
 add("original-eight-order",eq(d.args,E.original_arguments),d.args);
 add("original-eight-header",norm(d.header)===norm(parent.header),{selected:d.header,parent:parent.header});
 add("whole-parent-plus-exact-consequent",norm(d.result)===norm("("+parent.result+") ∧ "+E.history_result_prefix+" "+profile),{retained_parent:A.roles.parent_source,profile_facts:E.profile.length});
 add("whole-parent-return",norm(d.proof).includes(norm("have hParent := "+E.parent_name+" t ell W d e g hCommon hK3 refine ⟨hParent,?_⟩")),{callee:E.parent_name});
 add("internal-U2-selection",norm(d.proof).includes(norm("have hPrior := hParent.1.2 p L hHistory hEleven hcU hcT hcR hZero"))&&norm(d.proof).includes(norm("have hSets := hParent.2 p L hHistory hEleven hcU hcT hcR hZero"))&&norm(d.proof).includes(norm("(columnSum p L 2) (columnSum g W 2) hPrior.2 hSets.2.1 hGTen")),{no_new_U2_premise:!d.header.includes("hUTen")});
 let n=0;const renamed=a.replace(/^example\b/gm,()=>`theorem audit_${n++}`);
 add("three-full-audits",n===3,{count:n});
 const auditProofBase=E.public_name+" t ell W d e g hCommon hK3";
 for(let j=0;j<3;j++){
  const q=P(renamed,"audit_"+j),args=j===0?E.original_arguments:j===1?[...E.original_arguments,...E.history_arguments]:[...E.original_arguments,...E.history_arguments,"hGTen"];
  const result=j===0?d.result:j===1?"columnSum g W 2=10 → "+profile:profile;
  const proof=j===0?auditProofBase:"("+auditProofBase+").2 p L hHistory hEleven hcU hcT hcR hZero"+(j===2?" hGTen":"");
  add("audit-arguments-"+j,eq(q.args,args),{count:q.args.length,args:q.args});
  add("audit-full-result-"+j,norm(q.result)===norm(result),{fact_count:j===0?"whole parent plus consequent":20});
  add("audit-complete-application-"+j,norm(q.proof)===norm(proof),q.proof);
 }
 add("intended-queries",s.includes("#print axioms "+E.public_name)&&a.includes("#print axioms "+E.public_name),{source_and_imported_audit:true,invoked:false});
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-zero-g2ten-fourth-independent437-prefix-recovery-v1",status:failed.length?"FAIL_PREFIX_RECOVERY":"PASS_PREFIX_RECOVERY",checks,count:checks.length,passed:checks.length-failed.length,failed,qualification:"Separately executed recovery of the unreturned prefix of ERROR a14ff5df. These are new returned observations, not recovered original pass claims.",native:0,author_or_ancestor_replay:0};
}
