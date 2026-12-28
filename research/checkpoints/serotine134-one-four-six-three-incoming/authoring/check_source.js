function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkSource(I,H){
  const rows=[];
  const check=(name,ok,detail="")=>rows.push({name,pass:!!ok,detail});
  const eq=(name,a,b)=>check(name,a===b);
  const json=k=>JSON.parse(I.bodies[k]);
  const s=I.bodies["core:sources/OneFourSixThreeIncoming.lean.txt"];
  const audit=I.bodies["core:sources/ImportedAudit.lean.txt"];
  const api=json("core:API_BINDINGS.json"),extension=json("core:TYPE_EXTENSION.json");
  const donors=json("core:DONOR_BINDINGS.json"),dependency=json("core:DEPENDENCY_BINDING.json");
  const status=json("core:STATUS.json"),D=declarations(s),A=auditExamples(audit);
  const TD=declarations(I.bodies["template-source"]),PD=declarations(I.bodies["parent-source"]);
  const ns="P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming";
  const names=["actual196_one_four_six_three_incoming","actual196_one_four_six_three_retained_incoming","actual196_nine_fourteen_ten_twelve_deeper_nongrowing_frontier"];
  const eps=names.map(n=>ns+"."+n);
  const pinEqual=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  eq("input schema",I.schema,"p196-one-four-six-three-author-inputs-v1");
  for(const [k,r] of Object.entries(I.references))check("whole reference "+k,pinEqual(H(I.bodies[k]),r));
  eq("reference count",Object.keys(I.references).length,I.whole_reference_count);
  eq("reference byte sum",Object.values(I.references).reduce((a,x)=>a+x.bytes,0),I.whole_reference_bytes);
  eq("actual source commit",I.source_commit,"e5178b0bb24f28cd2aa0376d715c7c251f118151");
  eq("source namespace",I.module,ns);
  eq("complete declaration count",Object.keys(D).length,22);
  eq("private declaration count",Object.values(D).filter(x=>x.private).length,19);
  eq("public theorem count",Object.values(D).filter(x=>!x.private).length,3);
  eq("audit example count",A.length,3);
  eq("API endpoints",JSON.stringify(api.endpoints),JSON.stringify(eps));
  eq("numeric imported type count",api.explicit_imported_types,3);
  eq("source API pin",JSON.stringify(H(s)),JSON.stringify(api.source_pin));
  eq("audit API pin",JSON.stringify(H(audit)),JSON.stringify(api.audit_pin));
  for(let i=0;i<names.length;i++){
    const n=names[i],e=eps[i],t=rawType(D[n]),args=explicitArgs(t);
    eq(e+" raw public",api.raw_public_types[e],t);
    eq(e+" raw expanded",api.raw_expanded_types[e],A[i].raw);
    eq(e+" complete source/audit equality",t,A[i].raw);
    eq(e+" trimmed public",api.full_public_types[e],t.trim());
    eq(e+" trimmed expanded",api.full_expanded_types[e],A[i].raw.trim());
    eq(e+" argument order",JSON.stringify(args),JSON.stringify(api.argument_order[e]));
    eq(e+" explicit argument count",args.length,[9,10,9][i]);
    eq(e+" stored explicit argument count",api.explicit_argument_counts[e],args.length);
    eq(e+" exact audit caller",A[i].call,e+" "+args.join(" "));
    eq(e+" API caller",api.audit_callers[e],A[i].call);
    eq(e+" raw byte count",H(t).bytes,[1157,1230,4935][i]);
  }
  const prints=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  eq("source prints",JSON.stringify(prints(s)),JSON.stringify(eps));
  eq("audit prints",JSON.stringify(prints(audit)),JSON.stringify(eps));
  eq("two exact imports",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1])),JSON.stringify(dependency.imports));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
    check("source strict option "+option,s.includes("set_option "+option));
    check("audit strict option "+option,audit.includes("set_option "+option));
  }
  check("no sorry/admit/axiom/native_decide/unsafe/by_contra",!/^\s*(?:axiom|unsafe)\b|\b(?:sorry|admit|native_decide|by_contra)\b/m.test(s));
  check("old fourth-two public theorem absent",!s.includes("actual196_one_four_six_two_incoming"));
  eq("literal donor total",donors.declarations.length,15);
  for(const r of donors.declarations){
    eq("literal donor "+r.name,D[r.name].body,TD[r.name].body);
    check("literal donor pin "+r.name,pinEqual(H(D[r.name].body),r));
    check("private donor visibility "+r.name,D[r.name].private);
  }
  check("profile initial proof prefix literal",D.growing_one_four_six_three_profile.body.includes(donors.new_profile_prefix.literal_prefix)&&TD.growing_one_four_six_two_profile.body.includes(donors.new_profile_prefix.literal_prefix));

  const parentName="actual196_nine_fourteen_ten_twelve_return_frontier";
  const before=rawType(PD[parentName]),after=rawType(D[names[2]]);
  eq("complete parent raw bytes",H(before).bytes,3921);
  eq("extension complete before",extension.complete_before,before);
  eq("extension complete after",extension.complete_after,after);
  eq("forward frame exact single occurrence",before.split(extension.forward.before).length-1,1);
  eq("inverse frame exact single occurrence",after.split(extension.inverse.before).length-1,1);
  eq("whole forward type",before.replace(extension.forward.before,extension.forward.after),after);
  eq("whole inverse type",after.replace(extension.inverse.before,extension.inverse.after),before);
  eq("inserted type bytes",H(extension.forward.after).bytes-H(extension.forward.before).bytes,1014);
  check("parent raw pin",pinEqual(H(before),extension.before_pin));
  check("extended raw pin",pinEqual(H(after),extension.after_pin));
  const generic=rawType(D[names[0]]),retained=rawType(D[names[1]]);
  check("generic width qualification",generic.includes("(hW : 9 ≤ W)"));
  check("generic source width",generic.includes("8 ≤ L ∧ L+1 = W"));
  check("generic cover does not assert width ten",!generic.includes("10 ≤ W"));
  check("generic cover does not assume retained high-fourth",!generic.includes("(hhigh4 :"));
  check("retained high-fourth hypothesis exact",retained.includes("(hhigh4 : carry (columnSum d W) (W-4) = 1)"));
  check("retained current width and clock",retained.includes("10 ≤ W ∧ 13 ≤ k"));
  check("retained source width",retained.includes("9 ≤ L ∧ L+1 = W"));
  for(const [label,t] of [["general",generic],["retained",retained]]){
    check(label+" SAME actual source",t.includes("Canonical (orbit 196 (k-1)) p L"));
    check(label+" full join",t.includes("∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i"));
    check(label+" coupled guards",t.includes("e ≤ c ∧ e ≤ f"));
    check(label+" complete prefix",t.includes("[10,3+9*b,3+9*c,9*e]"));
    check(label+" low vector",t.includes("[0,1,b,c,e]"));
    check(label+" high vector",t.includes("[1,b,c,e,f]"));
    check(label+" overlap at length eight",t.includes("(L = 8 → f = e)"));
  }
  const scalar=D.three_after_affine_three_scalar.body;
  for(const x of ["e = (x+f)/10","(x+c)%10+(3+9*c+e)%10 = 3","x = 9*e ∧ e ≤ c ∧ e ≤ f ∧ (x+c)/10 = e","rcases hcCases","rcases heCases","rcases hfCases"])check("new scalar statement/proof "+x,scalar.includes(x));
  check("scalar binary substitutions only ordinary parameters",!scalar.includes("let "));
  const profile=D.growing_one_four_six_three_profile.body;
  check("new scalar applied to exact reflected ports",profile.includes("(p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))"));
  check("fourth emission uses correct target",profile.includes("(h3 : nextColumns p L 3 = 3)"));
  check("fourth low carry transported from scalar",profile.includes("exact ht.trans hl4scalar"));
  check("reflected width-eight overlap is exact index",profile.includes("have hindex : L-4 = 4 := by omega"));
  const gbody=D[names[0]].body;
  check("nongrowth handled explicitly",gbody.includes("have hnot : ¬ carry (columnSum p L) L = 0 := by"));
  check("zero outer contradiction uses positive field",gbody.includes("have hpositive := ha.2.1"));
  check("growing width from same transition",gbody.includes("[nextWidth,if_neg hnot] using hnext"));
  const center=D.growing_eight_affine_center_zero.body;
  check("width-eight reflection at index three",center.includes("ha.2.2.2.1 3 (by decide)"));
  check("reflection exactly p3=p4",center.includes("change p 3 = p 4 at hs"));
  check("central output same carry twice",center.includes("(p 4+carry p 4)%10+(p 3+carry p 4)%10"));
  check("named bit rewrites avoid let substitution",center.includes("rcases heCases with he0 | he1")&&!center.includes("with rfl"));
  const rbody=D[names[1]].body;
  for(const x of ["have hW9 : W = 9","have hL : L = 8","(hjoin 4 (by decide)).symm.trans hzero","one_four_six_three_low_four (columnSum d 9) h0 h1 h2 h3","change carry (columnSum d 9) 5 = 1 at hhigh4","canonical_clock_width_upper k W d hcanon"])check("retained-width proof "+x,rbody.includes(x));
  const wbody=D[names[2]].body;
  check("exact parent caller",wbody.includes("NineFourteenTenTwelveReturnFrontier."+parentName+"\n      k W d hcanon hW h0 h1 h2 h3"));
  check("retained same r high-field supplied",wbody.includes("(k-3) M r hcanR hM9 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hh.2.2.2.2"));
  check("next clock equality",wbody.includes("have hclock4 : (k-3)-1 = k-4 := by omega"));
  check("same new canonical clock rewritten",wbody.includes("rw [hclock4] at hcanS hstrictS"));
  check("nested growing arm retained",wbody.includes("exact Or.inr hRG"));
  check("initial growing arm retained",wbody.includes("hjoinP,Or.inr hPG"));
  check("wrapper records original clock sixteen",after.includes("10 ≤ M ∧ 16 ≤ k ∧ (k-4) < (k-3)"));
  check("wrapper SAME new canonical",after.includes("Canonical (orbit 196 (k-4)) s N"));
  check("wrapper SAME join to r",after.includes("nextColumns (columnSum s N) N i = columnSum r M i"));

  const cm=json("core-meta"),rt=json("core-tree"),research=json("research-tree"),cp=json("checkpoints-tree"),packet=json("packet-tree"),sources=json("sources-tree");
  eq("actual commit SHA",cm.sha,I.source_commit);
  eq("actual commit tree",cm.tree.sha,I.source_tree);
  eq("actual sole parent",JSON.stringify(cm.parents.map(x=>x.sha)),JSON.stringify(["551dfd2de8c5e667dfd8e0bbf20d7de666462532"]));
  eq("actual root tree identity",rt.sha,I.source_tree);
  eq("actual research tree path",rt.tree.find(x=>x.path==="research").sha,research.sha);
  eq("actual checkpoints tree path",research.tree.find(x=>x.path==="checkpoints").sha,cp.sha);
  eq("actual packet tree path",cp.tree.find(x=>x.path==="serotine134-one-four-six-three-incoming").sha,packet.sha);
  eq("actual sources tree path",packet.tree.find(x=>x.path==="sources").sha,sources.sha);
  for(const [n,t] of [["root",rt],["research",research],["checkpoints",cp],["packet",packet],["sources",sources]])eq(n+" complete tree",t.truncated,false);
  const leaves=[...packet.tree.filter(x=>x.type==="blob"),...sources.tree.map(x=>({...x,path:"sources/"+x.path}))];
  eq("exact core leaf count",leaves.length,8);
  for(const n of I.core_files){
    const leaf=leaves.find(x=>x.path===n),p=H(I.bodies["core:"+n]);
    eq("actual leaf type "+n,leaf.type,"blob");
    eq("actual leaf SHA "+n,leaf.sha,p.git_blob);
    eq("actual leaf bytes "+n,leaf.size,p.bytes);
  }
  const pg=json("parent-genuine"),tg=json("template-genuine");
  eq("current parent genuine status",pg.status,"SOURCE_API_PASS_NATIVE_PENDING");
  eq("current parent source authority",pg.source_origin_commit,dependency.mathematical_parent.commit);
  eq("current parent full source SHA",pg.source_sha256,H(I.bodies["parent-source"]).sha256);
  eq("current parent full audit SHA",pg.audit_sha256,H(I.bodies["parent-audit"]).sha256);
  eq("current parent raw imported contract",pg.raw_public_types[dependency.mathematical_parent.consumed_endpoint],before);
  eq("template genuine status",tg.status,"SOURCE_API_PASS_NATIVE_PENDING");
  eq("template genuine source authority",tg.source_origin_commit,donors.source.commit);
  eq("template complete source SHA",tg.source.sha256,H(I.bodies["template-source"]).sha256);
  eq("source-only current status",status.status,"SOURCE_ONLY_UNCOMPILED");
  eq("native acceptance false",status.native_acceptance,false);
  eq("new source independent review pending",status.independent_current_review,"pending");
  for(const k of ["lean_compiler_executions","scalar_census_executions","original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])eq("zero unperformed action "+k,status[k],0);
  eq("no scalar replay",I.scalar_census_replays,0);
  eq("no new external census",I.new_scalar_census,0);
  check("consultation disclosed",dependency.consultation.includes("Root independently confirmed")&&dependency.consultation.includes("not an independent review"));
  check("donor is not extra Lean import",donors.not_an_import===true);
  check("parent native status explicit",dependency.mathematical_parent.native_pending===true);
  return {schema:"p196-one-four-six-three-author-checks-v1",kind:"author static source/API/actual-origin checks; not Lean compilation or independent review",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows};
}
