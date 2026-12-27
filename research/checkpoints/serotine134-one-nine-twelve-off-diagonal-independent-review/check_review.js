function reviewConsumer(I,P,H){
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const eq=(a,b)=>a?.bytes===b?.bytes&&a?.sha256===b?.sha256&&(a?.git_blob||a?.git_blob_sha1)===(b?.git_blob||b?.git_blob_sha1);
 const stable=es=>JSON.stringify(es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})));
 const outside=(a,b,path)=>stable(a.tree.filter(e=>e.path!==path))===stable(b.tree.filter(e=>e.path!==path));
 const norm=x=>x.replace(/\s+/g,"");
 const tokenCount=(x,t)=>x.split(t).length-1;
 const raw=I.current_source,old=I.original_source,A=JSON.parse(I.current_input_text),C=I.current_contract;
 const currentFiles={...I.current_files,"SOURCE_INPUTS.json":I.current_input_text};
 add("actual original core",I.original_metadata.commit.sha===I.original_core,I.original_core);
 add("actual revision core",I.current_metadata.commit.sha===I.current_core,I.current_core);
 add("revision sole original parent",I.current_metadata.commit.parents.length===1&&I.current_metadata.commit.parents[0].sha===I.original_core,I.current_metadata.commit.parents.map(x=>x.sha));
 add("original ordered source dependencies",JSON.stringify(I.original_metadata.commit.parents.map(x=>x.sha))===JSON.stringify(["8e6bcb4a8a15ec6cf1569883af7bd87c5b75c02d","bbfdaeb3fd62e0c6c1967345bbb0fba9951f4a72"]));
 add("original tree identity",I.original_metadata.commit.tree.sha===I.original_metadata.root.sha);
 add("revision tree identity",I.current_metadata.commit.tree.sha===I.current_metadata.root.sha);
 for(const [parent,key,path]of [["root","research","research"],["research","checkpoints","checkpoints"],["checkpoints","packet",I.source_prefix.split("/").at(-1)],["packet","sources","sources"]]){
  for(const [label,M]of [["original",I.original_metadata],["current",I.current_metadata]]){
   add(label+" full "+key+" path",M[parent].tree.find(e=>e.path===path)?.sha===M[key].sha&&!M[key].truncated);
  }
 }
 for(const [label,a,b]of [["original",I.primary_parent_metadata,I.original_metadata],["revision",I.original_metadata,I.current_metadata]]){
  add(label+" root unaffected entries",outside(a.root,b.root,"research"));
  add(label+" research unaffected entries",outside(a.research,b.research,"checkpoints"));
  add(label+" checkpoint unaffected entries",outside(a.checkpoints,b.checkpoints,I.source_prefix.split("/").at(-1)));
 }
 const flat=M=>[...M.packet.tree.filter(e=>e.type==="blob"),...M.sources.tree.map(e=>({...e,path:"sources/"+e.path}))];
 const o=flat(I.original_metadata),n=flat(I.current_metadata);
 add("original exact eight files",o.length===8);
 add("current exact nine files",n.length===9&&Object.keys(currentFiles).length===9);
 const changed=n.filter(e=>!o.some(v=>v.path===e.path&&v.sha===e.sha)).map(e=>e.path).sort();
 add("exact five-path revision",JSON.stringify(changed)===JSON.stringify(["PROOF.md","REVIEW_RESPONSE.json","SOURCE_CONTRACT.json","SOURCE_INPUTS.json","sources/OneNineTwelveOffDiagonalIncomingProfile.lean.txt"].sort()),changed);
 add("no removed author paths",o.every(e=>n.some(v=>v.path===e.path)));
 for(const [path,body]of Object.entries(currentFiles)){
  const p=H(body),r=I.current_readbacks[path],e=n.find(x=>x.path===path);
  add("complete file pin "+path,eq(p,r.pin)&&p.git_blob===e?.sha&&r.exact&&r.tree_bound,p);
 }
 add("original source pin",eq(H(old),I.original_source_pin));
 add("current source pin",eq(H(raw),I.current_source_pin));
 add("unchanged audit pin",eq(H(I.audit),I.audit_pin));
 add("source matches actual input",A.source===raw&&A.audit===I.audit);
 add("current input complete pin",eq(H(I.current_input_text),I.current_input_pin));
 const restoredInput=I.current_input_text.replace(JSON.stringify(raw),JSON.stringify(old));
 add("exact old input reconstruction",eq(H(restoredInput),I.original_input_pin));
 add("one old compatibility span",tokenCount(old,I.source_delta.old_span)===1);
 add("one current compatibility span",tokenCount(raw,I.source_delta.new_span)===1);
 add("complete source forward equality",old.replace(I.source_delta.old_span,I.source_delta.new_span)===raw);
 add("complete source inverse equality",raw.replace(I.source_delta.new_span,I.source_delta.old_span)===old);
 add("exact32byte correction",H(raw).bytes-H(old).bytes===32);
 add("preventive response not native failure",I.author_response.status==="COMPLETE_UNCOMPILED_PREVENTIVE_SOURCE_REVISION"&&I.author_response.native_invocations===0);
 add("response old/current pins",eq(I.author_response.before,H(old))&&eq(I.author_response.after,H(raw)));
 add("response complete exact spans",I.author_response.old_span===I.source_delta.old_span&&I.author_response.new_span===I.source_delta.new_span);
 add("contract current source/audit pins",eq(C.source,H(raw))&&eq(C.audit,H(I.audit)));
 const ds=P.declarations(raw),ods=P.declarations(old),examples=P.auditExamples(I.audit);
 add("one public theorem no private classifier",ds.length===1&&ds[0].kind==="theorem"&&!ds[0].private);
 const d=ds[0],r=d.raw_type,oldProvider=P.declarations(A.dependencies.one_nine_twelve.content).find(x=>!x.private);
 add("exact qualified public endpoint",C.module==="P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile"&&d.name==="actual196_one_nine_twelve_off_diagonal_incoming_profile");
 add("seven minimal public arguments",JSON.stringify(P.explicitArguments(r))===JSON.stringify(["k","W","d","hcanon","h0","h1","h2"]));
 add("full audit type exact",examples.length===1&&examples[0].raw_type===r);
 add("audit exact explicit call",examples[0].body.trim()==="by\n  exact "+C.module+"."+C.endpoint+" k W d hcanon h0 h1 h2");
 add("corrected public type unchanged",ods.length===1&&ods[0].raw_type===r);
 add("source-contract raw type exact",C.interface.raw_type===r);
 add("raw973 trim967",H(r).bytes===973&&H(r.trim()).bytes===967);
 add("complete raw/trim type pins",eq(H(r),C.interface.raw_type_pin)&&eq(H(r.trim()),C.interface.trimmed_type_pin));
 const stack=[],pairs={")":"(","]":"[","}":"{"};let balanced=true;
 for(const ch of r){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){if(stack.pop()!==pairs[ch])balanced=false;}}
 add("complete type delimiters balanced",balanced&&stack.length===0);
 add("derived-clock public interface",!P.explicitArguments(r).includes("hk")&&!P.explicitArguments(r).includes("hW")&&!C.interface.supplied_positive_time&&!C.interface.supplied_width_guard);
 const projected=r.replace("(hcanon : Canonical (orbit 196 k) d W)","(hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)").replace(" ∧ u+v = 1","");
 add("exact provider type projection",projected===oldProvider.raw_type);
 add("author saved old type matches actual provider",A.oldRawType===oldProvider.raw_type);
 const imports=raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 add("four exact imports",JSON.stringify(imports)===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile","P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction"]));
 add("standalone audit imports current module",I.audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+C.module);
 for(const [label,t]of [["source",raw],["audit",I.audit]]){
  add(label+" importer namespaces",t.includes("open DecimalDigits FoldedDecimal Lychrel196"));
  add(label+" strict implicit scope",t.includes("set_option autoImplicit false"));
  add(label+" synchronous elaboration",t.includes("set_option Elab.async false"));
  add(label+" exact axiom target",t.split("\n").filter(x=>x.startsWith("#print axioms ")).join("\n")==="#print axioms "+C.module+"."+C.endpoint);
  add(label+" no escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(t));
 }
 add("Std-compatible explicit contradiction",raw.includes(I.source_delta.new_span)&&!/\bby_contra\b/.test(raw));
 add("shared width on same actual orbit",raw.includes("(DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans\n      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e V he)"));
 add("numeric width source supplies both bounds",raw.includes("obtain ⟨e,V,he,hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds k"));
 add("width at least three derived",raw.includes("have hW3 : 3 ≤ W := by omega"));
 add("width-three actual symmetry",raw.includes("columnSum_symmetric d W 0 (by omega)")&&raw.includes("have hi : W-1-0 = 2 := by omega")&&raw.includes("rw [hi,h0,h2] at hs"));
 add("positive clock derived after width4",raw.indexOf("have hk : 0 < k := by omega")>raw.indexOf("have hW4 : 4 ≤ W := by"));
 add("old profile exact nine-call vector",tokenCount(raw,"OneNineTwelveIncomingProfile.actual196_one_nine_twelve_incoming_profile\n      k W d hk hcanon hW4 h0 h1 h2")===1);
 const names=raw.slice(raw.indexOf("obtain ⟨hW6,")+8,raw.indexOf("⟩ :=",raw.indexOf("obtain ⟨hW6,"))).replace(/\s+/g,"").split(",");
 const ret=raw.slice(raw.lastIndexOf("exact ⟨hW6,")+7,raw.indexOf("⟩",raw.lastIndexOf("exact ⟨hW6,"))).replace(/\s+/g,"").split(",");
 add("entire returned witness/proof tuple retained",JSON.stringify(ret.filter(x=>x!=="huv"))===JSON.stringify(names),{obtained:names,returned:ret});
 add("only new returned proof is huv",ret.length===names.length+1&&ret.filter(x=>x==="huv").length===1);
 add("same predecessor time retained",r.includes("Canonical (orbit 196 (k-1)) r L"));
 const fields=[
 ["admissibility","Admissible L (columnSum r L)"],
 ["parent width lower bound","5 ≤ L"],
 ["growing width relation","L+1 = W"],
 ["terminal growth carry","carry (columnSum r L) L = 1"],
 ["next width join","nextWidth (columnSum r L) L = W"],
 ["all-column join","(∀ i : Nat, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i)"],
 ["full prefix","[columnSum r L 0,columnSum r L 1,columnSum r L 2] = [10,8+9*u,4+9*v]"],
 ["low ports","[carry (columnSum r L) 0,carry (columnSum r L) 1,\n        carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v]"],
 ["reflected ports","[carry (columnSum r L) L,carry (columnSum r L) (L-1),\n        carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t]"],
 ["width5 corner","(L = 5 → v = 0 ∧ t = u)"],
 ["width6 corner","(L = 6 → t = v)"]
 ];
 for(const [name,clause]of fields)add("retained "+name,r.includes(clause)&&oldProvider.raw_type.includes(clause));
 add("all three bit bounds preserved",r.includes("u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧ u+v = 1 ∧"));
 add("outer prefix projection",raw.includes("have hp0 : columnSum r L 0 = 10 := (List.cons.inj hprefix).1"));
 add("second prefix projection",norm(raw).includes(norm("(List.cons.inj (List.cons.inj hprefix).2).1")));
 add("third prefix projection",norm(raw).includes(norm("(List.cons.inj (List.cons.inj (List.cons.inj hprefix).2).2).1")));
 add("u two-case split from bound",raw.includes("have huCases : u = 0 ∨ u = 1 := by omega"));
 add("v two-case split from bound",raw.includes("have hvCases : v = 0 ∨ v = 1 := by omega"));
 add("both v splits retained",tokenCount(raw,"rcases hvCases with hv0 | hv1")===2);
 add("zero diagonal second simplification",raw.includes("simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hp1"));
 add("zero diagonal third simplification",raw.includes("simpa only [hv0,Nat.mul_zero,Nat.add_zero] using hp2"));
 add("one diagonal second simplification",raw.includes("simpa only [hu1,Nat.reduceMul,Nat.reduceAdd] using hp1"));
 add("one diagonal third simplification",raw.includes("simpa only [hv1,Nat.reduceMul,Nat.reduceAdd] using hp2"));
 const calls=[
 ["ten_eight_four","TenEightFourObstruction.actual196_ten_eight_four_impossible","(k-1) L r hr hp0 hp18 hp24",8,4],
 ["ten_seventeen_thirteen","TenSeventeenThirteenObstruction.actual196_ten_seventeen_thirteen_impossible","(k-1) L r hr hp0 hp117 hp213",17,13]
 ];
 for(const [role,fn,vector,second,third]of calls){
  const p=P.declarations(A.dependencies[role].content).filter(x=>!x.private);
  add(role+" exact all-times public input",p.length===1&&JSON.stringify(P.explicitArguments(p[0].raw_type))===JSON.stringify(["k","W","d","hcanon","h0","h1","h2"]));
  add(role+" exact source prefix API",p[0].raw_type.includes("(h0 : columnSum d W 0 = 10)")&&p[0].raw_type.includes("(h1 : columnSum d W 1 = "+second+")")&&p[0].raw_type.includes("(h2 : columnSum d W 2 = "+third+")")&&p[0].raw_type.trim().endsWith(": False"));
  add(role+" same selected row application",tokenCount(raw,fn)===1&&raw.includes(vector));
 }
 for(const [role,dep]of Object.entries(A.dependencies)){
  add(role+" complete supplied source pin",eq(H(dep.content),dep.pin));
  const auth=I.provider_authentication[role];
  add(role+" authenticated whole-source identity",role==="foundation"?eq(H(dep.content),auth.pin):dep.content===auth.source_body&&eq(H(dep.content),auth.source_pin));
  if(role!=="foundation"){
   const peer=JSON.parse(auth.report_body),endpoint=Object.keys(peer.raw_public_types)[0],d=P.declarations(dep.content).find(x=>!x.private);
   add(role+" genuine report full body pin",eq(H(auth.report_body),auth.report_pin));
   add(role+" genuine report same origin and type",peer.source_commit===auth.source_commit&&peer.raw_public_types[endpoint]===d.raw_type&&eq(peer.source,H(dep.content)));
   add(role+" source-peer only status",peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&!peer.native_acceptance&&peer.checks_failed===0);
  }
 }
 const fd=P.declarations(A.dependencies.foundation.content);
 const f=n=>fd.find(d=>d.name===n)?.raw_type||"";
 add("actual numeric width API",f("numeric196_width_bounds").includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 add("actual canonical decimal-length API",f("decimalLength_of_canonical").includes("decimalLength n = L"));
 add("actual column reflection API",f("columnSum_symmetric").includes("columnSum d L i = columnSum d L (L - 1 - i)"));
 add("1912 final sole report parent",I.provider_authentication.one_nine_twelve.final_metadata.parents.length===1&&I.provider_authentication.one_nine_twelve.final_metadata.parents[0].sha===I.provider_authentication.one_nine_twelve.report_commit);
 add("101713 final sole independent report parent",I.provider_authentication.ten_seventeen_thirteen.final_metadata.parents.length===1&&I.provider_authentication.ten_seventeen_thirteen.final_metadata.parents[0].sha===I.provider_authentication.ten_seventeen_thirteen.report_commit);
 add("101713 author-role disclosure",I.disclosure.reviewer_authored_dependency_101713&&I.provider_authentication.ten_seventeen_thirteen.independent_reviewer==="R126");
 add("current consumer independently authored",I.disclosure.reviewer_did_not_author_current_consumer);
 add("no scalar or proof/native execution",Object.entries(I.execution).filter(([k])=>k!=="author_reproduction").every(([,v])=>v===0));
 add("author26 reproduction separately attributed",I.execution.author_reproduction.exact&&I.execution.author_reproduction.result.checks_passed===26&&I.execution.author_reproduction.result.checks_failed===0);
 add("three mathematical imports remain native pending",C.native.accepted===false&&C.native.compiled===false&&C.native.required_pending_imports.length===3);
 add("outside current16",C.native.current_sixteen_membership===false);
 return {schema:"p196-r134-one-nine-twelve-off-diagonal-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:H(raw),audit:H(I.audit),native_acceptance:false,lean_parse_verified:false,scalar_censuses:0};
}
