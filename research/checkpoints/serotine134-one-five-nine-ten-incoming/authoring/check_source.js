function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkSource(I,H){
 const B=I.bodies,J=k=>JSON.parse(B[k]),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),xs=[],C=(name,pass)=>xs.push({name,pass:pass===true}),E=(name,a,b)=>C(name,same(a,b));
 const S=B["core:sources/OneFiveNineTenIncoming.lean.txt"],A=B["core:sources/ImportedAudit.lean.txt"],D=declarations(S),P=declarations(B["parent-source"]),Donor=declarations(B["accepted-helper-source"]),api=I.bound_api,coreApi=J("core:API_BINDINGS.json"),T=J("core:TYPE_EXTENSION.json"),prov=J("core:PROVENANCE.json"),parentReview=J("parent-genuine");
 for(const [k,p]of Object.entries(I.references))E("whole reference "+k,H(B[k]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 E("complete reference count",Object.keys(I.references).length,I.whole_reference_count);E("complete reference bytes",Object.values(I.references).reduce((n,p)=>n+p.bytes,0),I.whole_reference_bytes);
 const M=J("core-meta");E("actual source commit",M.sha,I.source_commit);E("actual source tree",M.tree.sha,I.source_tree);E("actual sole parent",M.parents.map(x=>x.sha),["b9f20933644821fa34953e711035cdd943ce1d9a"]);E("actual base tree",J("publication-base-meta").tree.sha,J("base-root").sha);
 for(const k of ["core-root","base-root","core-research","base-research","core-checkpoints","base-checkpoints","core-packet-tree","core-sources-tree"])E("complete ordinary tree "+k,J(k).truncated,false);
 const name=I.source_prefix.split("/").pop();
 E("root current research",J("core-root").tree.find(x=>x.path==="research").sha,J("core-research").sha);
 E("research current checkpoints",J("core-research").tree.find(x=>x.path==="checkpoints").sha,J("core-checkpoints").sha);
 E("current exact prefix",J("core-checkpoints").tree.find(x=>x.path===name).sha,J("core-packet-tree").sha);
 E("current source directory",J("core-packet-tree").tree.find(x=>x.path==="sources").sha,J("core-sources-tree").sha);
 E("source subtree",I.source_subtree,J("core-packet-tree").sha);
 E("literal outside research",J("core-root").tree.filter(x=>x.path!=="research"),J("base-root").tree.filter(x=>x.path!=="research"));
 E("literal outside checkpoints",J("core-research").tree.filter(x=>x.path!=="checkpoints"),J("base-research").tree.filter(x=>x.path!=="checkpoints"));
 E("only added checkpoint",J("core-checkpoints").tree.filter(x=>x.path!==name),J("base-checkpoints").tree);
 C("previous prefix absent",!J("base-checkpoints").tree.some(x=>x.path===name));
 E("eleven core texts",I.actual_core_leaves.length,11);
 for(const leaf of I.actual_core_leaves){const p=H(B["core:"+leaf.path]);C("actual core leaf "+leaf.path,leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);}
 E("source whole pin",H(S),api.source_pin);E("audit whole pin",H(A),api.audit_pin);
 E("only complete parent import",S.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming"]);
 E("audit exact current import",A.match(/^import .+$/gm),["import "+I.module]);
 E("fifteen source declarations",Object.keys(D).length,15);E("twelve private declarations",Object.values(D).filter(x=>x.private).length,12);
 E("exact public endpoints",Object.values(D).filter(x=>!x.private).map(x=>I.module+"."+x.name),api.endpoints);
 E("source-only status",J("core:STATUS.json").status,"SOURCE_ONLY_UNCOMPILED");C("source-only source marker",S.includes("SOURCE_ONLY_UNCOMPILED"));
 for(const txt of [S,A])for(const flag of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C("strict option "+(txt===S?"source ":"audit ")+flag,txt.includes(flag));
 C("no placeholders or unavailable tactics",!/\b(sorry|admit|by_contra|native_decide)\b/.test(S));
 for(const role of ["source","audit"]){E(role+" actual string origin",api[role+"_origin"],I.source_commit);E(role+" actual commit alias",api[role+"_origin_commit"],I.source_commit);E(role+" exact nested origin",api[role].commit,I.source_commit);E(role+" exact nested path",api[role].path,api[role+"_path"]);E(role+" exact nested pin",{bytes:api[role].bytes,sha256:api[role].sha256,git_blob:api[role].git_blob},H(role==="source"?S:A));}
 E("binding resolved",api.binding_pending,false);E("three numeric imported types",api.explicit_imported_types,3);E("standard trimmed map representation",api.representation,"standard-endpoint-maps-trimmed");
 const examples=auditExamples(A);E("three full imported examples",examples.length,3);
 for(let i=0;i<api.endpoints.length;i++){
  const e=api.endpoints[i],n=e.split(".").pop(),r=rawType(D[n]),args=explicitArgs(r);
  for(const k of ["raw_public_types","raw_expanded_types"])E("complete "+k+" "+n,api[k][e],r);
  for(const k of ["full_public_types","full_expanded_types"])E("complete "+k+" "+n,api[k][e],r.trim());
  E("exact imported example "+n,examples[i].raw,r);E("exact imported caller "+n,examples[i].call,e+" "+args.join(" "));
  E("explicit args "+n,api.argument_order[e],args);E("caller count "+n,api.explicit_argument_counts[e],[8,9,9][i]);
  E("raw bytes "+n,H(r).bytes,[626,1215,6069][i]);
  for(const map of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])E("literal provisional core map "+n+" "+map,coreApi[map][e],api[map][e]);
 }
 E("all source axiom prints",S.match(/^#print axioms .+$/gm),api.endpoints.map(e=>"#print axioms "+e));
 E("all imported axiom prints",A.match(/^#print axioms .+$/gm),api.endpoints.map(e=>"#print axioms "+e));
 E("ten accepted helpers",I.helper_names.length,10);
 for(const n of I.helper_names){E("complete accepted helper "+n,D[n].body,Donor[n].body);E("declared helper pin "+n,H(D[n].body),Object.fromEntries(Object.entries(prov.literal_helpers.find(x=>x.name===n)).filter(([k])=>["bytes","sha256","git_blob"].includes(k))));}
 const accepted=J("accepted-helper-result").accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions"),hp=H(B["accepted-helper-source"]);
 C("exact existing accepted helper source",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.source_bytes===hp.bytes&&accepted.source_sha256===hp.sha256);
 C("existing three accepted receipts",accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 E("helper accepted source provenance",prov.literal_helper_donor.commit,"a4f09476a9f76f606b7750b5ff665245da360efa");
 E("parent exact source",parentReview.source_origin_commit,I.parent_source_commit);E("parent current genuine qualification",parentReview.status,"SOURCE_API_PASS_NATIVE_PENDING");
 E("parent full source hash",parentReview.source.sha256,H(B["parent-source"]).sha256);E("parent original audit hash",parentReview.audit.sha256,H(B["parent-audit"]).sha256);
 E("parent current genuine reviewer",parentReview.reviewer,"Root95 independent complete TwoElevenNineOneIncoming review");E("parent genuine checks separately attributed",parentReview.checks_passed,84);
 C("upstream Task42 accepted metadata only",J("task42-accepted-result").transcript_valid===true&&J("task42-accepted-result").checks_failed===0&&J("task42-accepted-result").accepted_module_count===1&&J("task42-accepted-result").accepted_endpoint_count===8);

 const body=n=>D[n].body.slice(D[n].body.indexOf(":= by")+5),third=D.one_five_nine_third_scalar.body,fourth=D.one_five_nine_ten_fourth_scalar.body,physical=body("admissible_one_five_nine_ten_incoming"),actual=body("actual196_one_five_nine_ten_incoming"),wrapper=body("actual196_one_five_thirteen_nine_five_predecessors");
 for(const [label,s,terms]of [
  ["third",third,["(x a b c : Nat)","(_hback : b = (x+c)/10)","(_hemit : 9 = (x+a)%10+(4+9*a+b)%10)","x = 5+9*b ∧ (x+a)/10 = b","have ha01 : a = 0 ∨ a = 1","have hb01 : b = 0 ∨ b = 1","have hc01 : c = 0 ∨ c = 1"]],
  ["fourth",fourth,["(x b c e : Nat)","(_hback : c = (x+e)/10)","(_hemit : 10 = (x+b)%10+(5+9*b+c)%10)","x = 5+9*c ∧ (x+b)/10 = c","have hb01 : b = 0 ∨ b = 1","have hc01 : c = 0 ∨ c = 1","have he01 : e = 0 ∨ e = 1"]]
 ]){for(const term of terms)C("new "+label+" exact scalar field "+term,s.includes(term));C(label+" free binary split",s.includes("rcases")&&s.includes("constructor <;> omega")&&!s.includes("let "));}
 for(const [label,term]of [
  ["complete growth dichotomy","by_cases hng : carry p L = 0"],
  ["accepted outer obstruction","DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"],
  ["same physical head","growing_head p L 1 ha hg h0"],
  ["accepted second scalar","one_five_second_scalar (p 1) a b hx1 hab hbb hback1 he1"],
  ["named let-bit equality","rcases ha01 with ha0 | ha1"],
  ["same third high quotient","change b = (p 2+c)/10 at hback2"],
  ["same third emission","rw [h2,hp1,hl2] at he2"],
  ["new third application","one_five_nine_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2"],
  ["same third low transition","simpa only [hl2] using hl3a"],
  ["same fourth high quotient","change c = (p 3+e)/10 at hback3"],
  ["same fourth emission","rw [h3,hp2,hl3] at he3"],
  ["new fourth application","one_five_nine_ten_fourth_scalar (p 3) b c e hx3 hbb hcb heb hback3 he3"],
  ["same fourth low transition","simpa only [hl3] using hl4a"],
  ["all physical witness fields","refine ⟨hg,a,b,c,e,hab,hbb,hcb,heb,rfl,rfl,rfl,rfl,?_,?_,?_⟩"],
  ["complete physical low vector","change [0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,a,b,c]"],
  ["complete physical high vector","change [carry p L,a,b,c,e] = [1,a,b,c,e]"]
 ])C("physical "+label,physical.includes(term));
 for(const term of ["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","let e := carry p (L-4)"])C("actual reflected bit "+term,physical.includes(term));
 for(let i=1;i<=4;i++)C("reflected bit bounded "+i,physical.includes("(L-"+i+") (Nat.sub_le L "+i+")"));
 C("no let-bound substitution",!physical.includes("rcases ha01 with rfl"));
 for(const term of ["actual_predecessor k W d hk hcanon hW","admissible_one_five_nine_ten_incoming (columnSum p L) L ha hL","have hLW : L+1 = W","hg,hnext,hjoin,haeq,hbeq,hceq,heeq,hpre,hlow,hhigh"])C("actual complete application "+term,actual.includes(term));
 for(let i=0;i<4;i++)C("actual same join "+i,actual.includes("((hjoin "+i+" (by omega)).trans h"+i+")"));
 const pr=rawType(P[I.parent_endpoint]),nr=rawType(D.actual196_one_five_thirteen_nine_five_predecessors),ar=rawType(D.actual196_one_five_nine_ten_incoming);
 E("whole consumed parent raw",T.parent_raw_type,pr);E("exact parent4980",H(pr).bytes,4980);E("parent current genuine complete raw",parentReview.raw_public_types["P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming."+I.parent_endpoint],pr);
 C("complete parent imported example",auditExamples(B["parent-audit"]).some(x=>x.raw===pr&&x.call==="P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming."+I.parent_endpoint+" "+explicitArgs(pr).join(" ")));
 E("new full raw6069",T.new_raw_type,nr);E("new raw bytes",H(nr).bytes,6069);E("single new1089",H(T.insertion).bytes,1089);
 E("exact original ending",pr.slice(T.insertion_offset_characters),") ");E("insertion before final scope close",T.insertion_offset_characters,pr.lastIndexOf(")"));
 E("whole-type forward",pr.slice(0,T.insertion_offset_characters)+T.insertion+pr.slice(T.insertion_offset_characters),nr);
 E("whole-type inverse",nr.slice(0,T.insertion_offset_characters)+nr.slice(T.insertion_offset_characters+T.insertion.length),pr);
 E("unchanged current input binders",explicitArgs(nr),explicitArgs(pr));
 const rename={k:"((((k-1)-1)-1)-1)",W:"(W-1)",d:"t",p:"u",L:"M"},payload=ar.slice(ar.indexOf(" :\n")+3).trim().replace(/\b(k|W|d|p|L)\b/g,x=>rename[x]);
 E("capture-free clock width witness map",T.transport,rename);E("entire actual conclusion transported",T.transported_complete_standalone_conclusion,payload);E("only complete new actual payload",T.insertion," ∧\n      "+payload);
 const fields=s=>s.split(",").map(x=>x.trim()),old=fields(P[I.parent_endpoint].body.match(/  exact ⟨([\s\S]*)⟩$/)[1]),returned=fields(wrapper.match(/  exact ⟨([\s\S]*)⟩$/)[1]);
 const obtained=fields(wrapper.match(/obtain ⟨([^⟩]*)⟩ :=\n    TwoElevenNineOneIncoming/)[1]),newObtained=fields(wrapper.match(/obtain ⟨([^⟩]*)⟩ :=\n    actual196_one_five_nine_ten_incoming/)[1]);
 E("all50 old proof fields",old.length,50);E("all26 new proof fields",newObtained.length,26);E("literal parent obtained tuple",obtained,old);E("declared old tuple",T.old_proof_fields,old);E("declared new tuple",T.new_proof_fields,newObtained);E("complete old and new returned tuple",returned,[...old,...newObtained]);
 C("same terminal list copied",wrapper.includes("have ht := hpreT")&&wrapper.includes("simp only [List.cons.injEq,and_true] at ht"));
 C("same canonical fourth witness",wrapper.includes("((((k-1)-1)-1)-1) (W-1) t hcanT (by omega)"));
 C("all four same terminal columns",wrapper.includes("ht.1 ht.2.1 ht.2.2.1 ht.2.2.2"));
 C("new fifth actual clock",nr.includes("Canonical (orbit 196 (((((k-1)-1)-1)-1)-1)) u M"));
 C("new width one less than same terminal",nr.includes("M+1 = (W-1)"));
 C("all new joins back to same t",nr.includes("nextColumns (columnSum u M) M i = columnSum t (W-1) i"));
 E("Root consultation explicit",prov.consultation.agent,"/root");E("no independent author review claim",prov.consultation.independent_review_claimed,false);
 E("one new scalar diagnostic",prov.scalar_diagnostics.runs,1);E("new diagnostic states",J("core:NEW_SCALAR_DIAGNOSTICS.json").total_states,304);E("new diagnostic satisfiers",J("core:NEW_SCALAR_DIAGNOSTICS.json").total_satisfying,16);E("new diagnostic counterexamples",J("core:NEW_SCALAR_DIAGNOSTICS.json").counterexamples,[]);E("diagnostic not replayed by author checker",prov.scalar_diagnostics.rerun_by_author_checker,false);
 C("no old/native/original/ref operations",Object.values(prov.operations).every(x=>x===0));E("native not claimed",api.native_acceptance,false);
 const failures=xs.filter(x=>!x.pass);return {schema:"p196-one-five-nine-ten-author-checks-v1",checks_passed:xs.length-failures.length,checks_failed:failures.length,checks:xs,failures:failures.map(x=>x.name),scalar_program_executions:0,old_suite_replays:0,native_processes:0,original_requests:0};
}
